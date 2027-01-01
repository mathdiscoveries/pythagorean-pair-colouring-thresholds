# Colouring thresholds for Pythagorean pair graphs

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/pythagorean-pair-colouring-thresholds
- **Repository:** https://github.com/mathdiscoveries/pythagorean-pair-colouring-thresholds
- **License:** Apache-2.0

## Scope and Coverage

This Lean 4 + Mathlib package formalizes **17 compared declarations** (11 main theorems, 1 closed 5-cycle arithmetic witness `leg_five_cycle`, and 5 supporting monotonicity and mod-4 scaling lemmas) whose statements appear in `Challenge.lean` (holding Palomar Comparator `sorry` placeholders) and whose proofs are exported by `Solution.lean` (`comparator.json`), across **26,919 audited declarations** in `PythagoreanPairColouringThresholds/Verify.lean` (with `Verify/Part2.lean` and `Verify/Part3.lean`) and **44 tests** in `Sanity.lean` (in `Solution.lean` and the audited library declarations: zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only; `Challenge.lean` / `Solution.lean` comparison runs in the Palomar submission pipeline after submission):

- **Pythagorean-pair thresholds (`P_N`):** `pair_one` (`N_1 = 4`), `pair_two` (`N_2 = 5`), `pair_three` (`N_3 = 105`), `pair_four` (`N_4 = 510`).
- **Leg-pair thresholds and lower bound (`L_N`):** `leg_one` (`M_1 = 4`), `leg_two` (`M_2 = 40`), `leg_three` (`M_3 = 1080`), `leg_four_up_to_10000` (`L_m` admits a proper 4-colouring for every `m <= 10000`).
- **Obstructions and induced cores:** `obstruction_critical` (11-vertex 20-edge vertex-critical 4-chromatic obstruction in `P_105`), `leg_five_cycle` (5-cycle `9-12-16-30-40-9` in `L_40`), `pair_core_four` (154-vertex 4-uncolourable induced subgraph of `P_510`), `leg_core_three` (99-vertex 3-uncolourable induced subgraph of `L_1080`).
- **Structural monotonicity and mod-4 leg-pair scaling:** `legEdge_div_four_or` (every leg edge has an endpoint divisible by 4), `leg_colourable_lift_four` (`L_M` `k`-colourable implies `L_{4M+3}` `(k + 1)`-colourable), `colourable_page_mono` (page monotonicity of proper `k`-colourability), `threshold_succ_iff` (boundary characterization of positive thresholds), and `leg_threshold_scaling_four` (`M_{k+1} >= 4 M_k`).

## Build and Check

```bash
lake build
```

`lake build` compiles the default Lake targets (`Challenge`, `Solution`, and the Lean proof library). The optional audit modules can be built individually with `lake build PythagoreanPairColouringThresholds.Verify PythagoreanPairColouringThresholds.Sanity`, and `Challenge`/`Solution` equivalence checking runs via the external Palomar comparator against `comparator.json` in the Palomar submission pipeline after submission.

## Prior Work and Antecedents

- **N. Frantzikinakis, O. Klurman, and J. Moreira**, *"Partition regularity of Pythagorean pairs"* (*Forum of Mathematics, Pi* 13 (2025), e5; `https://doi.org/10.1017/fmp.2024.27`, `arXiv:2309.10636v5`) — Background source that proves partition regularity of distinct leg pairs and leg-hypotenuse pairs (Theorem 1.1) and the multiplicative density statement (Theorem 1.2), establishing finiteness of every threshold `N_k` and `M_k` without computing finite thresholds.
- **M. J. H. Heule, O. Kullmann, and V. W. Marek**, *"Solving and Verifying the Boolean Pythagorean Triples Problem via Cube-and-Conquer"* (`https://doi.org/10.1007/978-3-319-40970-2_15`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Sections 1, 6: Theorem 1 establishes the 2-colour 3-uniform Pythagorean triple threshold Ptn(2)=7825 via Cube-and-Conquer and a nearly 200-terabyte DRAT proof (68-gigabyte compressed certificate).
- **R. Xiao**, *"Quantitative lower bound for Pythagorean pairs in boxes of prime powers"* (`https://arxiv.org/abs/2610.20311`, `arXiv:2610.20311v1`, 2026) — Background source establishing a quantitative lower bound on leg-pair-free subsets of multiplicative prime-power boxes (Theorem 1.1) and contrasting it with the odd-number parity barrier refined here modulo 4.
- **L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann, and P. Schneider-Kamp**, *"Efficient Certified RAT Verification"* (`https://doi.org/10.1007/978-3-319-63046-5_14`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Sections 4, 6: introduces the Linear RAT (LRAT) clausal proof format, `drat-trim -L` emission of clause-ID hints from DRAT proofs, and certified LRAT verification in Coq and ACL2.
- **A. D. AtLee**, *"Pythagorean Graphs"* (`https://demonstrations.wolfram.com/PythagoreanGraphs/`, Wolfram Demonstrations Project, 2011) — Background source (primary demonstration summary/metadata verified). Interactive visualization of integer graphs connecting any two sides or the two legs of a Pythagorean triple without computing finite chromatic thresholds.
- **J. Cooper, M. Filaseta, J. Harrington, and D. White**, *"On colorings of Pythagorean triples within colorings of the positive integers"* (*J. Combin. Number Theory* 6(1) (2014), 1–16; `Zbl 1374.11033`, `https://zbmath.org/6411910`) — Background source (abstract/zbMATH record verified; no numbered statement cited). Contextual attribution for finite Pythagorean-triple colourings on `{1, ..., n}` under the capped hypotenuse convention `c <= n`.
- **L. Cruz-Filipe, J. Marques-Silva, and P. Schneider-Kamp**, *"Formally Verifying the Solution to the Boolean Pythagorean Triples Problem"* (*Journal of Automated Reasoning* 63(3) (2019), 695–722; `https://doi.org/10.1007/s10817-018-9490-4`, `Zbl 1468.68318`) — Background source (Crossref/zbMATH record verified; no numbered statement cited). Formal verification in Coq of the Boolean Pythagorean triples SAT refutation.
- **R. Xiao**, *"Pythagorean pairs in boxes of prime powers"* (`https://arxiv.org/abs/2610.11965`, `arXiv:2610.11965v2`, 2026) — Background source (arXiv record and abstract verified; no numbered internal statement cited). Companion upper bound `f(N) << N^N (log log N)^(-1/1296)` on leg-pair-free subsets of multiplicative prime-power boxes.
- **N. Frantzikinakis, O. Klurman, and J. Moreira**, *"Partition regularity of generalized Pythagorean pairs"* (`https://arxiv.org/abs/2407.08360`, `arXiv:2407.08360v3`, 2024) — Background source (arXiv record and abstract verified; no numbered internal statement cited). Extends infinitary partition regularity to generalized homogeneous quadratic equations `a x^2 + b y^2 = c z^2`.
- **J. Cooper and R. Overstreet**, *"Coloring so that no Pythagorean Triple is Monochromatic"* (`https://arxiv.org/abs/1505.02222`, `arXiv:1505.02222v1`, 2015) — Background source (arXiv record and abstract verified; no numbered internal statement cited). Computational SAT study finding a 2-colouring of `{1, ..., 7664}` avoiding monochromatic Pythagorean triples.
- **J. Leng**, *"A new proof of two-color partition regularity of Pythagorean triples"* (`arXiv:2609.34676`, 2026) — Background source (abstract read), named in the paper as related work.
- **W. J. Wesley**, *"An elementary proof of the 2-regularity of Pythagorean triples"* (`arXiv:2609.39063`, 2026) — Background source (abstract read), named in the paper as related work.
- **J. Cooper and C. Poirel**, *"Pythagorean Partition-Regularity and Ordered Triple Systems with the Sum Property"* (`arXiv:0809.3478`, 2008) — Background source (abstract read), named in the paper as related work.


## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
