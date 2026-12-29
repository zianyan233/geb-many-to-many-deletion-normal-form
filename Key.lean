import Mathlib.Order.Zorn
import Mathlib.Data.Set.Finite.Basic

/- A normal form for bilateral contracts. No economics library required. -/
namespace Pruning
open Set
universe u
variable {X : Type u}

structure Side (X : Type u) where
  pick : Set X → Set X
  feasible : ∀ U, pick U ⊆ U
  sub : ∀ {U V : Set X}, U ⊆ V → ∀ {x}, x ∈ U → x ∈ pick V → x ∈ pick U
  irc : ∀ {U V : Set X}, pick V ⊆ U → U ⊆ V → pick U = pick V

variable (C D : Side X) {U V W P Q : Set X} {x : X}

def want (S : Set X) : Set X := {z | z ∈ C.pick (insert z S)}

theorem want_down (h : P ⊆ Q) : want C Q ⊆ want C P :=
  fun z hz => C.sub (insert_subset_insert h) (mem_insert z P) hz

theorem want_here (hx : x ∈ P) : x ∈ want C P ↔ x ∈ C.pick P := by
  unfold want
  rw [mem_ofPred, insert_eq_of_mem hx]

theorem picks_want : C.pick P ⊆ want C P :=
  fun _ hx => (want_here C (C.feasible _ hx)).mpr hx

theorem absorb (h : C.pick P ⊆ Q) : want C Q ⊆ want C P := by
  intro z hz
  have ss : C.pick (insert z (P ∪ Q)) ⊆ insert z Q := by
    intro y hy
    rcases C.feasible _ hy with e | (hp | hq)
    · exact Or.inl e
    · exact Or.inr (h (C.sub (Subset.trans subset_union_left (subset_insert _ _)) hp hy))
    · exact Or.inr hq
  have he := C.irc ss (insert_subset_insert (subset_union_right : Q ⊆ P ∪ Q))
  apply want_down C (subset_union_left : P ⊆ P ∪ Q)
  change z ∈ C.pick (insert z (P ∪ Q))
  rw [← he]
  exact hz

theorem shield (h : P ∩ want C Q ⊆ Q) : want C Q ⊆ want C P := by
  have hh : C.pick (P ∪ Q) ⊆ Q := by
    intro y hy
    rcases C.feasible _ hy with hp | hq
    · exact h ⟨hp, want_down C subset_union_right (picks_want C hy)⟩
    · exact hq
  exact Subset.trans (absorb C hh) (want_down C subset_union_left)

def Stable (S : Set X) : Prop :=
  S ⊆ C.pick S ∧ S ⊆ D.pick S ∧ want C S ∩ want D S ⊆ S

theorem flip_stable (h : Stable C D U) : Stable D C U :=
  ⟨h.2.1, h.1, fun _ hx => h.2.2 ⟨hx.2, hx.1⟩⟩

def test (S : Set X) := want C (D.pick S) ∩ want D (C.pick S)

theorem safe_side (h : Stable C D P) (hu : P ⊆ U) : P ⊆ want C (D.pick U) := by
  have hh : D.pick U ∩ want C P ⊆ P :=
    fun _ hz => h.2.2 ⟨hz.2, want_down D hu (picks_want D hz.1)⟩
  exact Subset.trans h.1 (Subset.trans (picks_want C) (shield C hh))

theorem safe (h : Stable C D P) (hu : P ⊆ U) : P ⊆ test C D U :=
  fun _ hx => ⟨safe_side C D h hu hx, safe_side D C (flip_stable C D h) hu hx⟩

def Guard (U V : Set X) := D.pick U ∩ want C (D.pick V) ⊆ D.pick V
def Later (U V : Set X) := V ⊆ U ∧ Guard C D U V ∧ Guard D C U V

theorem guard_trans (h : Guard C D U V) (k : Guard C D V W) : Guard C D U W :=
  fun _ hx => k ⟨h ⟨hx.1, shield C k hx.2⟩, hx.2⟩

theorem later_trans (h : Later C D U V) (k : Later C D V W) : Later C D U W :=
  ⟨Subset.trans k.1 h.1, guard_trans C D h.2.1 k.2.1, guard_trans D C h.2.2 k.2.2⟩

theorem guard_step (h : V ⊆ U) (k : test C D U ⊆ V) : Guard C D U V := by
  have hh : C.pick (D.pick U) ⊆ D.pick V := by
    intro z hz
    have dz := C.feasible _ hz
    exact D.sub h (k ⟨picks_want C hz, want_down D (C.feasible U) (picks_want D dz)⟩) dz
  exact fun _ hx => D.sub h (k ⟨absorb C hh hx.2,
    want_down D (C.feasible U) (picks_want D hx.1)⟩) hx.1

theorem later_step (h : V ⊆ U) (k : test C D U ⊆ V) : Later C D U V :=
  ⟨h, guard_step C D h k, guard_step D C h (fun _ hx => k ⟨hx.2,hx.1⟩)⟩

theorem guard_limit {F : Set (Set X)} (ch : IsChain (Later C D) F)
    (hu : U ∈ F) : Guard C D U (⋂₀ F) := by
  let H : Set X := {y | ∃ T ∈ F, y ∈ D.pick T}
  have subH : ∀ T ∈ F, D.pick T ⊆ H := fun T ht _ hy => ⟨T, ht, hy⟩
  have kept : C.pick H ⊆ D.pick (⋂₀ F) := by
    intro y hy
    obtain ⟨T, ht, dy⟩ := C.feasible H hy
    apply D.sub (sInter_subset_of_mem ht) _ dy
    apply mem_sInter.mpr
    intro L hl
    by_cases e : T = L
    · exact e ▸ D.feasible T dy
    rcases ch ht hl e with f | g
    · exact D.feasible L (f.2.1 ⟨dy, want_down C (subH L hl) (picks_want C hy)⟩)
    · exact g.1 (D.feasible T dy)
  exact fun _ hx => kept ((want_here C (subH U hu hx.1)).mp (absorb C kept hx.2))

theorem later_limit {F : Set (Set X)} (ch : IsChain (Later C D) F)
    (hu : U ∈ F) : Later C D U (⋂₀ F) := by
  have rev : ∀ {R S}, Later C D R S → Later D C R S :=
    fun h => ⟨h.1, h.2.2, h.2.1⟩
  exact ⟨sInter_subset_of_mem hu, guard_limit C D ch hu,
    guard_limit D C (fun _ ha _ hb he => (ch ha hb he).imp rev rev) hu⟩

theorem test_anti (h : Later C D U V) : test C D V ⊆ test C D U :=
  fun _ hx => ⟨shield C h.2.1 hx.1, shield D h.2.2 hx.2⟩

/-- Generated menus. The empty intersection starts the process. -/
inductive Reach : Set X → Prop where
  | step {U V : Set X} : Reach U → V ⊆ U → test C D U ⊆ V → Reach V
  | lim {F : Set (Set X)} : IsChain (Later C D) F → (∀ T ∈ F, Reach T) → Reach (⋂₀ F)

theorem invariants (r : Reach C D U) :
    test C D U ⊆ U ∧ ∀ S, Stable C D S → S ⊆ U := by
  induction r with
  | step _ h k ih =>
    exact ⟨Subset.trans (test_anti C D (later_step C D h k)) k,
      fun S hs => Subset.trans (safe C D hs (ih.2 S hs)) k⟩
  | lim ch _ ih =>
    exact ⟨fun _ hx => mem_sInter.mpr fun T ht =>
      (ih T ht).1 (test_anti C D (later_limit C D ch ht) hx),
      fun S hs _ hx => mem_sInter.mpr fun T ht => (ih T ht).2 S hs hx⟩

def Normal (U : Set X) := Reach C D U ∧ U ⊆ test C D U

theorem exists_normal : ∃ N, Normal C D N := by
  let M := {U : Set X // Reach C D U}
  let r : M → M → Prop := fun a b => Later C D a.val b.val
  have upper : ∀ F : Set M, IsChain r F → ∃ b, ∀ a ∈ F, r a b := by
    intro F ch
    let G := Subtype.val '' F
    have chain : IsChain (Later C D) G := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact ch ha hb (fun e => hne (congrArg Subtype.val e))
    have reached : ∀ T ∈ G, Reach C D T := by
      rintro _ ⟨a, _, rfl⟩
      exact a.property
    exact ⟨⟨⋂₀ G, Reach.lim chain reached⟩, fun a ha =>
      later_limit C D chain (mem_image_of_mem _ ha)⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded upper
    (fun h k => later_trans C D h k)
  have h := (invariants C D m.property).1
  exact ⟨m.val, m.property, (hm ⟨_, Reach.step m.property h Subset.rfl⟩
    (later_step C D h Subset.rfl)).1⟩

theorem fixed (h : Normal C D U) : test C D U = U :=
  Subset.antisymm (invariants C D h.1).1 h.2

theorem endpoint (h : test C D U = U) : Stable C D (C.pick U) := by
  have k : U ⊆ test C D U := h.ge
  have a := C.feasible U
  refine ⟨fun _ hx => C.sub a hx hx, fun _ hx => (want_here D hx).mp (k (a hx)).2, ?_⟩
  intro z hz
  have b : z ∈ want C (D.pick U) := absorb C (Subset.rfl : C.pick U ⊆ C.pick U) hz.1
    |> want_down C (D.feasible U)
  have zu : z ∈ U := h.le ⟨b, hz.2⟩
  exact (want_here C zu).mp (absorb C Subset.rfl hz.1)

theorem reverse_fixed (h : test C D U = U) : test D C U = U :=
  (inter_comm _ _).trans h

theorem endpoints (h : Normal C D U) :
    Stable C D (C.pick U) ∧ Stable C D (D.pick U) :=
  ⟨endpoint C D (fixed C D h), flip_stable D C (endpoint D C (reverse_fixed C D (fixed C D h)))⟩

/-- Only the smaller menu needs to be pre-fixed. -/
theorem guard_prefixed (h : V ⊆ U) (p : test C D V ⊆ V) : Guard C D U V := by
  intro x hx
  have d := want_down D (Subset.trans (C.feasible V) h) (picks_want D hx.1)
  exact D.sub h (p ⟨hx.2, d⟩) hx.1

theorem test_bound (h : V ⊆ U) (p : test C D V ⊆ V) : test C D V ⊆ test C D U :=
  test_anti C D ⟨h, guard_prefixed C D h p,
    guard_prefixed D C h (fun _ hx => p ⟨hx.2, hx.1⟩)⟩

theorem fixed_survives (r : Reach C D U) (e : test C D V = V) : V ⊆ U := by
  induction r with
  | step _ _ k ih => exact Subset.trans (Subset.trans e.ge (test_bound C D ih e.le)) k
  | lim _ _ ih => exact fun _ hx => mem_sInter.mpr fun T ht => ih T ht hx

theorem greatest (h : Normal C D U) : IsGreatest {V | test C D V = V} U :=
  ⟨fixed C D h, fun _ e => fixed_survives C D h.1 e⟩

theorem confluence (h : Normal C D U) (k : Normal C D V) : U = V :=
  (greatest C D h).unique (greatest C D k)

def Full (U : Set X) := U ⊆ C.pick U ∧ U ⊆ D.pick U

theorem collapse (h : Normal C D U) : (∃! S, Stable C D S) ↔ Full C D U := by
  constructor
  · rintro ⟨S, _, unique⟩
    obtain ⟨a, b⟩ := endpoints C D h
    have e := (unique _ a).trans (unique _ b).symm
    have incl : U ⊆ C.pick U := by
      intro z hz
      obtain ⟨p,q⟩ := h.2 hz
      rw [← e] at p
      exact a.2.2 ⟨p,q⟩
    exact ⟨incl, e ▸ incl⟩
  · intro f
    have a := (endpoints C D h).1
    rw [Subset.antisymm (C.feasible U) f.1] at a
    refine ⟨U, a, fun S hs => ?_⟩
    have hu := (invariants C D h.1).2 S hs
    exact Subset.antisymm hu (fun _ hx => hs.2.2
      ⟨want_down C hu (picks_want C (f.1 hx)), want_down D hu (picks_want D (f.2 hx))⟩)

/-- No new stable outcomes even at intermediate menus. -/
def Relative (U S : Set X) := S ⊆ U ∧ S ⊆ C.pick S ∧ S ⊆ D.pick S ∧
  U ∩ (want C S ∩ want D S) ⊆ S

theorem lift_relative (p0 : test C D U ⊆ U) (r : Relative C D U P) :
    Stable C D P := by
    obtain ⟨hu, a, b, no⟩ := r
    have p : D.pick U ∩ want C P ⊆ P := fun _ hx =>
      no ⟨D.feasible U hx.1, hx.2, want_down D hu (picks_want D hx.1)⟩
    have q : C.pick U ∩ want D P ⊆ P := fun _ hx =>
      no ⟨C.feasible U hx.1, want_down C hu (picks_want C hx.1), hx.2⟩
    exact ⟨a, b, fun _ hx => no ⟨p0
      ⟨shield C p hx.1, shield D q hx.2⟩, hx⟩⟩

theorem restriction (r : Reach C D U) : Relative C D U P ↔ Stable C D P := by
  constructor
  · exact lift_relative C D (invariants C D r).1
  · intro h
    exact ⟨(invariants C D r).2 _ h, h.1, h.2.1, fun _ hx => h.2.2 hx.2⟩

variable (L R : X → X → Prop)

def LocalTo := ∀ (x : X) (P : Set X), x ∈ want C {y ∈ P | L x y} → x ∈ want C P

def Arc (U : Set X) (x y : X) := x ∈ U ∧ L x y ∧
  ∃ H : Set X, H ⊆ U ∧ H ⊆ C.pick H ∧ x ∉ want C H ∧ y ∈ H

def Edge (U : Set X) (x y : X) := Arc C L U x y ∨ Arc D R U x y

def Sinks (U : Set X) := ∀ T : Set X, T ⊆ U → T.Nonempty →
  ∃ x ∈ T, ∀ y ∈ T, ¬ Edge C D L R U x y

theorem link_next (loc : LocalTo C L) (h : test C D U = U)
    (xu : x ∈ U) (bad : x ∉ C.pick U) :
    ∃ y ∈ U, y ∉ D.pick U ∧ Arc C L U x y := by
  have fail : x ∉ want C (C.pick U) := fun hx =>
    bad ((want_here C xu).mp (absorb C Subset.rfl hx))
  apply Classical.byContradiction
  intro hn
  apply fail
  apply loc
  apply want_down C _ (h.ge xu).1
  intro y hy
  exact Classical.byContradiction fun b =>
    hn ⟨y, C.feasible U hy.1, b, xu, hy.2, C.pick U, C.feasible U,
      fun _ hz => C.sub (C.feasible U) hz hz, fail, hy.1⟩

theorem no_arc (a : U ⊆ C.pick U) {y : X} (e : Arc C L U x y) : False := by
  obtain ⟨xu, _, H, hu, _, fail, _⟩ := e
  exact fail (want_down C hu (picks_want C (a xu)))

theorem graph (lc : LocalTo C L) (ld : LocalTo D R) (h : Normal C D U) :
    Full C D U ↔ Sinks C D L R U := by
  constructor
  · intro f T _ ht
    obtain ⟨x,hx⟩ := ht
    exact ⟨x,hx,fun _ _ e => e.elim (no_arc C L f.1) (no_arc D R f.2)⟩
  · intro sinks
    let T := {z ∈ U | z ∉ C.pick U ∨ z ∉ D.pick U}
    have empty : ∀ z, z ∉ T := by
      intro z hz
      obtain ⟨w,hw,stop⟩ := sinks T (fun _ hx => hx.1) ⟨z,hz⟩
      rcases hw.2 with a | b
      · obtain ⟨y,yu,dy,e⟩ := link_next C D L lc (fixed C D h) hw.1 a
        exact stop y ⟨yu,Or.inr dy⟩ (Or.inl e)
      · obtain ⟨y,yu,cy,e⟩ := link_next D C R ld (reverse_fixed C D (fixed C D h)) hw.1 b
        exact stop y ⟨yu,Or.inl cy⟩ (Or.inr e)
    exact ⟨fun z hz => Classical.byContradiction fun b => empty z ⟨hz,Or.inl b⟩,
      fun z hz => Classical.byContradiction fun b => empty z ⟨hz,Or.inr b⟩⟩

theorem characterization (lc : LocalTo C L) (ld : LocalTo D R) :
    ∃! N, Normal C D N ∧ ((∃! S, Stable C D S) ↔ Full C D N) ∧
      (Full C D N ↔ Sinks C D L R N) := by
  obtain ⟨N,h⟩ := exists_normal C D
  exact ⟨N, ⟨h, collapse C D h, graph C D L R lc ld h⟩, fun _ k => confluence C D k.1 h⟩

#print axioms guard_limit
#print axioms invariants
#print axioms restriction
#print axioms exists_normal
#print axioms endpoints
#print axioms confluence
#print axioms collapse
#print axioms link_next
#print axioms graph
#print axioms characterization

/-- A survivor may have different stable witnesses on the two sides. -/
theorem two_witnesses (h : Normal C D U) (z : X) :
    z ∈ U ↔ (∃ S, Stable C D S ∧ z ∈ want C S) ∧
      (∃ T, Stable C D T ∧ z ∈ want D T) := by
  obtain ⟨a,b⟩ := endpoints C D h
  constructor
  · intro hz
    exact ⟨⟨_, b, (h.2 hz).1⟩, ⟨_, a, (h.2 hz).2⟩⟩
  · rintro ⟨⟨S,hs,hz⟩,⟨T,ht,hz'⟩⟩
    have all := (invariants C D h.1).2
    have p : D.pick U ∩ want C S ⊆ S := fun _ hx =>
      hs.2.2 ⟨hx.2, want_down D (all _ hs) (picks_want D hx.1)⟩
    have q : C.pick U ∩ want D T ⊆ T := fun _ hx =>
      ht.2.2 ⟨want_down C (all _ ht) (picks_want C hx.1), hx.2⟩
    exact (fixed C D h).le ⟨shield C p hz, shield D q hz'⟩

#print axioms two_witnesses

def SetStable (S : Set X) := C.pick S = S ∧ D.pick S = S ∧
  ∀ Z : Set X, Z.Nonempty → Disjoint Z S →
    ¬ (Z ⊆ C.pick (S ∪ Z) ∩ D.pick (S ∪ Z))

theorem blocking_iff (S : Set X) : SetStable C D S ↔ Stable C D S := by
  constructor
  · rintro ⟨a,b,n⟩
    refine ⟨a.ge,b.ge,?_⟩
    intro z hz
    apply Classical.byContradiction
    intro h
    apply n {z} (singleton_nonempty _) (disjoint_singleton_left.mpr h)
    rw [union_singleton]
    exact singleton_subset_iff.mpr hz
  · rintro ⟨a,b,n⟩
    refine ⟨Subset.antisymm (C.feasible S) a, Subset.antisymm (D.feasible S) b, ?_⟩
    rintro Z ⟨x,hx⟩ d k
    have h : insert x S ⊆ S ∪ Z := insert_subset (Or.inr hx) subset_union_left
    exact disjoint_left.mp d hx (n ⟨C.sub h (mem_insert x S) (k hx).1,
      D.sub h (mem_insert x S) (k hx).2⟩)

open Relation

private theorem finite_sink {r : X → X → Prop} (ac : ∀ z, ¬ TransGen r z z)
    (T : Set X) (ft : T.Finite) (nt : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, ¬ TransGen r x y := by
  induction T, ft using Set.Finite.induction_on with
  | empty => exact (not_nonempty_empty nt).elim
  | @insert a S _ _ ih =>
    by_cases h : S.Nonempty
    · obtain ⟨x,hx,m⟩ := ih h
      by_cases p : TransGen r x a
      · refine ⟨a,mem_insert _ _,?_⟩
        rintro y (rfl|hy)
        · exact ac _
        · exact fun t => m y hy (p.trans t)
      · refine ⟨x,Or.inr hx,?_⟩
        rintro y (rfl|hy)
        · exact p
        · exact m y hy
    · refine ⟨a,mem_insert _ _,?_⟩
      rintro y (rfl|hy)
      · exact ac _
      · exact (h ⟨y,hy⟩).elim

theorem finite_cycles (lc : LocalTo C L) (ld : LocalTo D R)
    (h : Normal C D U) (fin : U.Finite) :
    (∃! S, SetStable C D S) ↔ ∀ z, ¬ TransGen (Edge C D L R U) z z := by
  simp only [blocking_iff, collapse C D h]
  constructor
  · intro f z path
    have no : ∀ {v w}, Edge C D L R U v w → False :=
      fun e => e.elim (no_arc C L f.1) (no_arc D R f.2)
    cases path with
    | single e => exact no e
    | tail _ e => exact no e
  · intro ac
    apply (graph C D L R lc ld h).mpr
    intro T tu nt
    obtain ⟨x,hx,m⟩ := finite_sink ac T (fin.subset tu) nt
    exact ⟨x,hx,fun y hy e => m y hy (TransGen.single e)⟩

#print axioms blocking_iff
#print axioms finite_cycles

/-- The interval cut with buyer upper endpoint A and seller upper endpoint B. -/
def cut (A B : Set X) := want C B ∩ want D A

theorem keeps_top (s : Stable C D P) (a : P ⊆ U) (b : U ⊆ want D P) :
    C.pick U = P := by
  have m : C.pick U ⊆ P := fun _ hx =>
    s.2.2 ⟨want_down C a (picks_want C hx), b (C.feasible _ hx)⟩
  rw [← C.irc m a]
  exact Subset.antisymm (C.feasible _) s.1

theorem order_test (s : Stable C D P) (t : Stable C D Q) :
    Q ⊆ want D P ↔ C.pick (P ∪ Q) = P := by
  constructor
  · exact fun h => keeps_top C D s subset_union_left
      (union_subset (Subset.trans s.2.1 (picks_want D)) h)
  · intro e
    have k : P ∩ want D Q ⊆ Q := by
      intro x hx
      have hp : x ∈ C.pick (P ∪ Q) := e.symm ▸ hx.1
      exact t.2.2 ⟨want_down C subset_union_right (picks_want C hp), hx.2⟩
    exact Subset.trans t.2.1 (Subset.trans (picks_want D) (shield D k))

theorem recover_cut (a : Stable C D P) (b : Stable C D Q)
    (c : C.pick (P ∪ Q) = P) (d : D.pick (Q ∪ P) = Q) :
    C.pick (cut C D P Q) = P ∧ D.pick (cut C D P Q) = Q ∧
    test C D (cut C D P Q) = cut C D P Q := by
  have h : P ⊆ cut C D P Q := subset_inter
    ((order_test D C (flip_stable C D b) (flip_stable C D a)).mpr d)
    (Subset.trans a.2.1 (picks_want D))
  have k : Q ⊆ cut C D P Q := subset_inter
    (Subset.trans b.1 (picks_want C)) ((order_test C D a b).mpr c)
  have ca := keeps_top C D a h inter_subset_right
  have db := keeps_top D C (flip_stable C D b) k inter_subset_left
  exact ⟨ca, db, by unfold test; rw [ca, db]; rfl⟩

theorem fixed_pair (e : test C D U = U) :
    Stable C D (C.pick U) ∧ Stable C D (D.pick U) ∧
    C.pick (C.pick U ∪ D.pick U) = C.pick U ∧
    D.pick (D.pick U ∪ C.pick U) = D.pick U ∧
    cut C D (C.pick U) (D.pick U) = U :=
  ⟨endpoint C D e, flip_stable D C (endpoint D C (reverse_fixed C D e)),
    C.irc subset_union_left (union_subset (C.feasible U) (D.feasible U)),
    D.irc subset_union_left (union_subset (D.feasible U) (C.feasible U)), e⟩

theorem interval_iff (e : test C D U = U) :
    Relative C D U P ↔ Stable C D P ∧ C.pick (C.pick U ∪ P) = C.pick U ∧
      D.pick (D.pick U ∪ P) = D.pick U := by
  obtain ⟨a,b,_,_,_⟩ := fixed_pair C D e
  constructor
  · intro r
    have s := lift_relative C D e.le r
    exact ⟨s, (order_test C D a s).mp (fun _ hx => (e.ge (r.1 hx)).2),
      (order_test D C (flip_stable C D b) (flip_stable C D s)).mp
        (fun _ hx => (e.ge (r.1 hx)).1)⟩
  · rintro ⟨s,c,d⟩
    have h := (order_test C D a s).mpr c
    have k := (order_test D C (flip_stable C D b) (flip_stable C D s)).mpr d
    exact ⟨fun _ hx => e.le ⟨k hx,h hx⟩, s.1, s.2.1, fun _ hx => s.2.2 hx.2⟩

#print axioms test_bound
#print axioms greatest
#print axioms recover_cut
#print axioms fixed_pair
#print axioms interval_iff

/-- Main conclusion directly for blocking by arbitrary nonempty sets. -/
theorem set_normal_form (lc : LocalTo C L) (ld : LocalTo D R) :
    ∃! N, Normal C D N ∧ IsGreatest {V | test C D V = V} N ∧
      SetStable C D (C.pick N) ∧ SetStable C D (D.pick N) ∧
      (∀ x, x ∈ N ↔ (∃ S, SetStable C D S ∧ x ∈ want C S) ∧
        (∃ T, SetStable C D T ∧ x ∈ want D T)) ∧
      ((∃! S, SetStable C D S) ↔ C.pick N = N ∧ D.pick N = N) ∧
      ((∃! S, SetStable C D S) ↔ Sinks C D L R N) := by
  simp only [blocking_iff]
  obtain ⟨N,h⟩ := exists_normal C D
  have hf : Full C D N ↔ C.pick N = N ∧ D.pick N = N :=
    ⟨fun a => ⟨Subset.antisymm (C.feasible _) a.1, Subset.antisymm (D.feasible _) a.2⟩,
      fun a => ⟨a.1.ge, a.2.ge⟩⟩
  have e := endpoints C D h
  exact ⟨N, ⟨h, greatest C D h, e.1, e.2, two_witnesses C D h,
    (collapse C D h).trans hf, (collapse C D h).trans (graph C D L R lc ld h)⟩,
    fun _ k => confluence C D k.1 h⟩

#print axioms set_normal_form
end Pruning
