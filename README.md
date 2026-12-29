# A deletion normal form for many-to-many matching

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Zenodo DOI](https://doi.org/10.5281/zenodo.25753289)

Motivated by [Gutin, Neary and Yeo, §5, p. 541](https://arxiv.org/pdf/2106.12977v4#page=26); [Sadler (JET 2026), §4 Proposition 2](https://doi.org/10.1016/j.jet.2026.106208) already gives a many-to-many normal-form uniqueness characterization in a finite network-formation model. This independent contract-choice formulation assumes substitutes, set IRC and blocking by sets of new contracts, allowing arbitrary bilateral contract sets and multiple contracts per pair. Every exhaustive batch order preserves the stable family and computes the greatest fixed menu; uniqueness is full acceptance or a sink in every nonempty induced rejection subgraph (acyclicity for finite menus). The two-witness description and fixed-menu interval correspondence are established for this formulation. Stable existence and interval reduction have known proofs. We do not identify the two models, claim a strict generalization or priority, or cover one-sided networks, unrestricted complementarities or every core notion.

[Gutin、Neary 与 Yeo 在第 5 节第 541 页提出的历史问题](https://arxiv.org/pdf/2106.12977v4#page=26)，[Sadler（JET 2026，第 4 节命题 2）](https://doi.org/10.1016/j.jet.2026.106208) 已在有限网络形成模型中给出多对多匹配唯一性的正规形判据。本文是另一种双边合同选择表述：允许任意合同集、同一对参与者间多个合同，在可替代性、集合式 IRC 与新合同集阻挡的假设下，证明任意穷尽的分批删除及链交保持全部稳定结果、计算最大不动菜单，并得到双方全收与拒绝图每个非空诱导子图有汇点的唯一性判据；有限时即无有向环。另给出双见证刻画及小不动菜单与稳定区间的对应。存在性与区间约化已有证明。本文不声称两种模型等价、严格推广或首解，也不涵盖单边网络、任意互补性或所有核心概念。

## Verification

Lean 4.36.0, Mathlib v4.36.0: one portable module, 19 standard-axiom checks. Generated-menu existence and preservation, greatest fixed point, set-blocking characterization, split witnesses, finite cycles and interval cuts. Agent aggregation, ordinal scheduling, quota specialization, translation of opposite comparisons and examples on paper. Independent Python checks on 1,225 ordered three-contract markets and finite examples.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Gutin, Neary and Yeo, Games and Economic Behavior 141 (2023), 529–547, §5 p. 541, historical many-to-many question (author manuscript §5 p. 26)](https://arxiv.org/pdf/2106.12977v4#page=26)
- [Unique stable matchings, Theorem 1, p. 536](https://doi.org/10.1016/j.geb.2023.07.010)
- [Sadler, Classical matching via network formation, Journal of Economic Theory 236 (2026), 106208, §4 Proposition 2 (prior many-to-many normal-form uniqueness characterization)](https://doi.org/10.1016/j.jet.2026.106208)
- [Hatfield and Kominers, Games and Economic Behavior 101 (2017), 78–97, Definition 2](https://doi.org/10.1016/j.geb.2016.01.002)
- [Danilov and Koshevoy, Stable sets of contracts in two-sided markets](https://arxiv.org/abs/2108.06786)
- [Bonifacio et al., Cycles to compute the full set of many-to-many stable matchings](https://doi.org/10.1016/j.mathsocsci.2022.03.001)
- [Bonifacio et al., RedNIE 99, §3, Theorem 1 (interval reduction)](https://rednie.eco.unc.edu.ar/files/DT/99.pdf#page=9)
- [Danilov and Shamkanov, A short way to stability, Lemmas 1–2](https://arxiv.org/abs/2511.16104v2)
- [Lehmann, Revealed Preferences for Matching with Contracts, §7.1 (2)](https://arxiv.org/pdf/1908.08823#page=12)
- [Gutin, Neary and Yeo, Finding all stable matchings with assignment constraints](https://doi.org/10.1016/j.geb.2024.09.004)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
