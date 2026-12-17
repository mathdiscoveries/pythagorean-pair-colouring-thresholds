/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part490

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21697 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 928) ∨ v 669 ∨ v 670 ∨ v 671 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 928 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 669) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 672) := (Or.elim (step1622 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step59 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21698 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1120) ∨ v 669 ∨ v 670 ∨ v 671 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1120 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 669) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 672) := (Or.elim (step1630 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step59 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21699 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1260) ∨ v 669 ∨ v 670 ∨ v 671 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1260 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 669) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 672) := (Or.elim (step1634 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step59 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21700 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1428) ∨ v 669 ∨ v 670 ∨ v 671 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1428 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 669) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 672) := (Or.elim (step1638 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step59 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21702 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1700) ∨ v 669 ∨ v 670 ∨ v 671 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1700 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 669) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 672) := (Or.elim (step1646 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step59 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21703 (v : Nat → Prop) (input : SourceCNF v) : v 1078 ∨ v 669 ∨ v 670 ∨ v 671 ∨ v 1077 ∨ v 1079 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1078) := fun z => denied (Or.inl z)
  have h1 : (¬ v 669) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1077) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1079) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 672) := (Or.elim (step21230 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step59 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21704 (v : Nat → Prop) (input : SourceCNF v) : v 277 ∨ v 278 ∨ v 279 ∨ v 669 ∨ v 670 ∨ v 671 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 277) := fun z => denied (Or.inl z)
  have h1 : (¬ v 278) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 279) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 669) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 672) := (Or.elim (step21293 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step59 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21705 (v : Nat → Prop) (input : SourceCNF v) : v 893 ∨ v 669 ∨ v 670 ∨ v 671 ∨ v 894 ∨ v 895 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 893) := fun z => denied (Or.inl z)
  have h1 : (¬ v 669) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 894) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 895) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 672 := (Or.elim (step59 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step21561 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21706 (v : Nat → Prop) (input : SourceCNF v) : v 677 ∨ v 669 ∨ v 670 ∨ v 671 ∨ v 678 ∨ v 679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 677) := fun z => denied (Or.inl z)
  have h1 : (¬ v 669) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 678) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 679) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 672) := (Or.elim (step21669 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step59 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21707 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 396) ∨ v 525 ∨ v 526 ∨ v 527 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 396 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 525) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 526) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 527) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 528) := (Or.elim (step970 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step48 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21708 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 660) ∨ v 525 ∨ v 526 ∨ v 527 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 660 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 525) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 526) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 527) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 528) := (Or.elim (step1298 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step48 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21709 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 704) ∨ v 525 ∨ v 526 ∨ v 527 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 704 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 525) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 526) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 527) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 528) := (Or.elim (step1302 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step48 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21710 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1040) ∨ v 525 ∨ v 526 ∨ v 527 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1040 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 525) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 526) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 527) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 528) := (Or.elim (step1314 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step48 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21711 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1404) ∨ v 525 ∨ v 526 ∨ v 527 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1404 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 525) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 526) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 527) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 528) := (Or.elim (step1318 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step48 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21712 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1500) ∨ v 525 ∨ v 526 ∨ v 527 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1500 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 525) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 526) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 527) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 528) := (Or.elim (step1322 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step48 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21713 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1972) ∨ v 525 ∨ v 526 ∨ v 527 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1972 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 525) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 526) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 527) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 528) := (Or.elim (step1330 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step48 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21714 (v : Nat → Prop) (input : SourceCNF v) : v 219 ∨ v 217 ∨ v 218 ∨ v 525 ∨ v 526 ∨ v 527 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 219) := fun z => denied (Or.inl z)
  have h1 : (¬ v 217) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 218) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 525) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 526) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 527) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 528 := (Or.elim (step48 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => tail))))))
  exact (Or.elim (step21409 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step21715 (v : Nat → Prop) (input : SourceCNF v) : v 879 ∨ v 525 ∨ v 526 ∨ v 527 ∨ v 877 ∨ v 878 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 879) := fun z => denied (Or.inl z)
  have h1 : (¬ v 525) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 526) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 527) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 877) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 878) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 528) := (Or.elim (step21520 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step48 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21716 (v : Nat → Prop) (input : SourceCNF v) : v 337 ∨ v 338 ∨ v 339 ∨ v 525 ∨ v 526 ∨ v 527 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 337) := fun z => denied (Or.inl z)
  have h1 : (¬ v 338) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 339) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 525) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 526) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 527) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 528 := (Or.elim (step48 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => tail))))))
  exact (Or.elim (step21557 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step21717 (v : Nat → Prop) (input : SourceCNF v) : v 893 ∨ v 525 ∨ v 526 ∨ v 527 ∨ v 894 ∨ v 895 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 893) := fun z => denied (Or.inl z)
  have h1 : (¬ v 525) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 526) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 527) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 894) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 895) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 528 := (Or.elim (step48 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step21560 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21718 (v : Nat → Prop) (input : SourceCNF v) : v 1538 ∨ v 525 ∨ v 526 ∨ v 527 ∨ v 1537 ∨ v 1539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1538) := fun z => denied (Or.inl z)
  have h1 : (¬ v 525) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 526) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 527) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1537) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1539) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 528) := (Or.elim (step21673 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step48 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21719 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 173) ∨ v 466 ∨ v 467 ∨ v 468 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 173 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 466) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 467) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 468) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 465) := (Or.elim (step323 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step41 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21720 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 177) ∨ v 466 ∨ v 467 ∨ v 468 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 177 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 466) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 467) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 468) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 465) := (Or.elim (step355 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step41 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21721 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 429) ∨ v 466 ∨ v 467 ∨ v 468 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 429 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 466) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 467) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 468) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 465) := (Or.elim (step1087 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step41 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
