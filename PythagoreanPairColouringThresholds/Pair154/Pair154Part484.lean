/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part483

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21522 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 704) ∨ v 877 ∨ v 878 ∨ v 879 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 704 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 877) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 878) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 879) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 880) := (Or.elim (step1686 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step77 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21523 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 768) ∨ v 877 ∨ v 878 ∨ v 879 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 768 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 877) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 878) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 879) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 880) := (Or.elim (step1790 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step77 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21524 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 884) ∨ v 877 ∨ v 878 ∨ v 879 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 884 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 877) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 878) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 879) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 880 := (Or.elim (step77 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step1970 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21525 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 924) ∨ v 877 ∨ v 878 ∨ v 879 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 924 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 877) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 878) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 879) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 880) := (Or.elim (step1974 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step77 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21526 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1100) ∨ v 877 ∨ v 878 ∨ v 879 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1100 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 877) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 878) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 879) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 880) := (Or.elim (step1978 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step77 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21527 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1276) ∨ v 877 ∨ v 878 ∨ v 879 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1276 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 877) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 878) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 879) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 880) := (Or.elim (step1982 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step77 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21528 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 306) ∨ v 1097 ∨ v 1099 ∨ v 1100 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 306 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1097) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1099) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1100) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1098) := (Or.elim (step720 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step95 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21529 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 658) ∨ v 1097 ∨ v 1099 ∨ v 1100 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 658 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1097) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1099) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1100) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1098) := (Or.elim (step1580 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step95 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21530 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 878) ∨ v 1097 ∨ v 1099 ∨ v 1100 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 878 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1097) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1099) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1100) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1098) := (Or.elim (step1976 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step95 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21531 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 958) ∨ v 1097 ∨ v 1099 ∨ v 1100 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 958 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1097) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1099) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1100) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1098) := (Or.elim (step2092 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step95 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21532 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1006) ∨ v 1097 ∨ v 1099 ∨ v 1100 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1006 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1097) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1099) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1100) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1098) := (Or.elim (step2140 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step95 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21533 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1054) ∨ v 1097 ∨ v 1099 ∨ v 1100 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1054 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1097) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1099) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1100) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1098) := (Or.elim (step2200 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step95 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21534 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1458) ∨ v 1097 ∨ v 1099 ∨ v 1100 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1458 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1097) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1099) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1100) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1098) := (Or.elim (step2260 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step95 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21535 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 238) ∨ v 881 ∨ v 883 ∨ v 884 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 238 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 881) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 883) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 884) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 882) := (Or.elim (step548 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step78 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21536 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 338) ∨ v 881 ∨ v 883 ∨ v 884 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 338 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 881) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 883) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 884) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 882) := (Or.elim (step844 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step78 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21537 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 558) ∨ v 881 ∨ v 883 ∨ v 884 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 558 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 881) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 883) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 884) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 882) := (Or.elim (step1376 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step78 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21538 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 778) ∨ v 881 ∨ v 883 ∨ v 884 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 778 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 881) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 883) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 884) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 882) := (Or.elim (step1812 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step78 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21539 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 814) ∨ v 881 ∨ v 883 ∨ v 884 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 814 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 881) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 883) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 884) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 882) := (Or.elim (step1884 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step78 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21540 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 878) ∨ v 881 ∨ v 883 ∨ v 884 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 878 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 881) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 883) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 884) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 882) := (Or.elim (step1968 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step78 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21541 (v : Nat → Prop) (input : SourceCNF v) : v 415 ∨ v 413 ∨ v 416 ∨ v 881 ∨ v 883 ∨ v 884 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 415) := fun z => denied (Or.inl z)
  have h1 : (¬ v 413) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 416) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 881) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 883) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 884) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 882) := (Or.elim (step21500 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step78 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21542 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 339) ∨ v 813 ∨ v 814 ∨ v 816 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 339 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 813) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 814) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 816) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 815) := (Or.elim (step841 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step72 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21543 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 383) ∨ v 813 ∨ v 814 ∨ v 816 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 383 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 813) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 814) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 816) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 815) := (Or.elim (step949 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step72 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21544 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 611) ∨ v 813 ∨ v 814 ∨ v 816 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 611 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 813) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 814) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 816) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 815) := (Or.elim (step1493 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step72 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21545 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 719) ∨ v 813 ∨ v 814 ∨ v 816 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 719 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 813) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 814) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 816) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 815 := (Or.elim (step72 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1709 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))
end Pair154Certificate
