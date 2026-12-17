/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part497

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21868 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 719) ∨ v 1697 ∨ v 1698 ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 719 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1697) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1699) := (Or.elim (step1737 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step133 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21869 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 799) ∨ v 1697 ∨ v 1698 ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 799 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1697) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1699) := (Or.elim (step1877 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step133 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21870 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1019) ∨ v 1697 ∨ v 1698 ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1019 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1697) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1699) := (Or.elim (step2169 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step133 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21871 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1359) ∨ v 1697 ∨ v 1698 ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1359 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1697) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1699) := (Or.elim (step2489 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step133 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21872 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1499) ∨ v 1697 ∨ v 1698 ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1499 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1697) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1699) := (Or.elim (step2597 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step133 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21873 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1539) ∨ v 1697 ∨ v 1698 ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1539 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1697) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1699) := (Or.elim (step2633 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step133 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21874 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1663) ∨ v 1697 ∨ v 1698 ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1663 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1697) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1699) := (Or.elim (step2685 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step133 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21875 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1679) ∨ v 1697 ∨ v 1698 ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1679 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1697) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1699) := (Or.elim (step2689 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step133 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21877 (v : Nat → Prop) (input : SourceCNF v) : v 1629 ∨ v 1630 ∨ v 1632 ∨ v 1697 ∨ v 1698 ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1629) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1630) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1632) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1697) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1699 := (Or.elim (step133 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21742 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step21878 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 346) ∨ v 577 ∨ v 579 ∨ v 580 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 346 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 577) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 579) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 580) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 578) := (Or.elim (step852 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step53 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21879 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 398) ∨ v 577 ∨ v 579 ∨ v 580 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 398 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 577) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 579) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 580) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 578) := (Or.elim (step996 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step53 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21880 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 418) ∨ v 577 ∨ v 579 ∨ v 580 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 418 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 577) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 579) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 580) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 578) := (Or.elim (step1060 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step53 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21881 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 462) ∨ v 577 ∨ v 579 ∨ v 580 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 462 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 577) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 579) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 580) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 578) := (Or.elim (step1148 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step53 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21882 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 574) ∨ v 577 ∨ v 579 ∨ v 580 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 574 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 577) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 579) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 580) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 578) := (Or.elim (step1404 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step53 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21883 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1390) ∨ v 577 ∨ v 579 ∨ v 580 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1390 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 577) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 579) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 580) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 578) := (Or.elim (step1456 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step53 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21884 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1506) ∨ v 577 ∨ v 579 ∨ v 580 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1506 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 577) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 579) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 580) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 578) := (Or.elim (step1460 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step53 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21885 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1630) ∨ v 577 ∨ v 579 ∨ v 580 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1630 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 577) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 579) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 580) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 578) := (Or.elim (step1464 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step53 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21886 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 333) ∨ v 1150 ∨ v 1151 ∨ v 1152 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 333 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1150) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1152) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1149) := (Or.elim (step823 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step97 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21887 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 477) ∨ v 1150 ∨ v 1151 ∨ v 1152 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 477 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1150) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1152) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1149) := (Or.elim (step1223 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step97 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21888 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 697) ∨ v 1150 ∨ v 1151 ∨ v 1152 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 697 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1150) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1152) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1149) := (Or.elim (step1663 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step97 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21889 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1037) ∨ v 1150 ∨ v 1151 ∨ v 1152 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1037 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1150) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1152) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1149) := (Or.elim (step2175 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step97 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21890 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1197) ∨ v 1150 ∨ v 1151 ∨ v 1152 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1197 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1150) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1152) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1149) := (Or.elim (step2287 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step97 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21891 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1245) ∨ v 1150 ∨ v 1151 ∨ v 1152 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1245 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1150) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1152) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1149) := (Or.elim (step2291 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step97 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21892 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1317) ∨ v 1150 ∨ v 1151 ∨ v 1152 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1317 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1150) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1152) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1149) := (Or.elim (step2295 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step97 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
