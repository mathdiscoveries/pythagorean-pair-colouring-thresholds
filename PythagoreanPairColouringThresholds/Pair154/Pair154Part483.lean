/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part482

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21491 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1223) ∨ v 2037 ∨ v 2038 ∨ v 2040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1223 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2037) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2038) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 2039 := (Or.elim (step154 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2373 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21492 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1631) ∨ v 2037 ∨ v 2038 ∨ v 2040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1631 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2037) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2038) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 2039) := (Or.elim (step2681 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step154 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21493 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1799) ∨ v 2037 ∨ v 2038 ∨ v 2040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1799 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2037) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2038) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 2039) := (Or.elim (step2737 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step154 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21494 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2015) ∨ v 2037 ∨ v 2038 ∨ v 2040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2015 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2037) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2038) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 2039) := (Or.elim (step2785 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step154 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21496 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 310) ∨ v 413 ∨ v 415 ∨ v 416 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 310 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 413) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 415) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 416) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 414) := (Or.elim (step728 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step36 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21497 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 382) ∨ v 413 ∨ v 415 ∨ v 416 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 382 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 413) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 415) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 416) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 414) := (Or.elim (step928 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step36 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21498 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 610) ∨ v 413 ∨ v 415 ∨ v 416 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 610 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 413) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 415) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 416) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 414) := (Or.elim (step1032 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step36 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21499 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 778) ∨ v 413 ∨ v 415 ∨ v 416 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 778 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 413) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 415) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 416) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 414) := (Or.elim (step1040 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step36 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21500 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 882) ∨ v 413 ∨ v 415 ∨ v 416 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 882 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 413) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 415) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 416) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 414) := (Or.elim (step1044 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step36 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21502 (v : Nat → Prop) (input : SourceCNF v) : v 520 ∨ v 413 ∨ v 415 ∨ v 416 ∨ v 517 ∨ v 519 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 520) := fun z => denied (Or.inl z)
  have h1 : (¬ v 413) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 415) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 416) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 517) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 519) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 414 := (Or.elim (step36 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21285 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step21503 (v : Nat → Prop) (input : SourceCNF v) : v 740 ∨ v 413 ∨ v 415 ∨ v 416 ∨ v 737 ∨ v 739 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 740) := fun z => denied (Or.inl z)
  have h1 : (¬ v 413) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 415) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 416) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 737) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 739) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 414) := (Or.elim (step21322 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step36 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21506 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1584) ∨ v 1777 ∨ v 1778 ∨ v 1779 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1584 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1778) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1779) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1780) := (Or.elim (step2650 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step140 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21507 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1600) ∨ v 1777 ∨ v 1778 ∨ v 1779 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1600 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1778) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1779) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1780 := (Or.elim (step140 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step2666 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21508 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 318) ∨ v 1581 ∨ v 1583 ∨ v 1584 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 318 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1581) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1583) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1584) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1582) := (Or.elim (step784 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step127 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21509 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 658) ∨ v 1581 ∨ v 1583 ∨ v 1584 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 658 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1581) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1583) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1584) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1582) := (Or.elim (step1592 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step127 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21510 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1018) ∨ v 1581 ∨ v 1583 ∨ v 1584 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1018 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1581) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1583) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1584) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1582) := (Or.elim (step2164 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step127 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21513 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1978) ∨ v 1581 ∨ v 1583 ∨ v 1584 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1978 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1581) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1583) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1584) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1582) := (Or.elim (step2652 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step127 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21515 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 527) ∨ v 1401 ∨ v 1402 ∨ v 1404 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 527 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1401) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1402) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1404) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1403) := (Or.elim (step1317 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step114 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21516 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 539) ∨ v 1401 ∨ v 1402 ∨ v 1404 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 539 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1401) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1402) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1404) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1403) := (Or.elim (step1345 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step114 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21517 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1119) ∨ v 1401 ∨ v 1402 ∨ v 1404 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1119 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1401) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1402) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1404) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1403) := (Or.elim (step2273 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step114 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21518 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1499) ∨ v 1401 ∨ v 1402 ∨ v 1404 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1499 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1401) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1402) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1404) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1403) := (Or.elim (step2509 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step114 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21519 (v : Nat → Prop) (input : SourceCNF v) : v 1870 ∨ v 1401 ∨ v 1402 ∨ v 1404 ∨ v 1869 ∨ v 1872 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1870) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1401) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1402) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1404) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1869) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1872) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1403 := (Or.elim (step114 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21386 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21520 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 528) ∨ v 877 ∨ v 878 ∨ v 879 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 528 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 877) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 878) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 879) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 880) := (Or.elim (step1306 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step77 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21521 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 660) ∨ v 877 ∨ v 878 ∨ v 879 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 660 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 877) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 878) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 879) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 880) := (Or.elim (step1578 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step77 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))
end Pair154Certificate
