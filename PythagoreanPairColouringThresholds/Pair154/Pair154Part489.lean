/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part488

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21647 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1149) ∨ v 862 ∨ v 863 ∨ v 864 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1149 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 862) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 863) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 864) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 861) := (Or.elim (step1955 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step76 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21648 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1437) ∨ v 862 ∨ v 863 ∨ v 864 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1437 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 862) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 863) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 864) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 861) := (Or.elim (step1959 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step76 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21649 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2037) ∨ v 862 ∨ v 863 ∨ v 864 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2037 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 862) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 863) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 864) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 861) := (Or.elim (step1963 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step76 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21650 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 446) ∨ v 1533 ∨ v 1535 ∨ v 1536 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 446 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1533) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1535) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1536) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1534) := (Or.elim (step1136 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step124 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21651 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 638) ∨ v 1533 ∨ v 1535 ∨ v 1536 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 638 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1533) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1535) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1536) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1534) := (Or.elim (step1564 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step124 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21652 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1150) ∨ v 1533 ∨ v 1535 ∨ v 1536 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1150 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1533) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1535) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1536) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1534) := (Or.elim (step2304 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step124 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21653 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1598) ∨ v 1533 ∨ v 1535 ∨ v 1536 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1598 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1533) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1535) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1536) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1534) := (Or.elim (step2616 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step124 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21655 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1918) ∨ v 1533 ∨ v 1535 ∨ v 1536 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1918 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1533) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1535) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1536) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1534) := (Or.elim (step2628 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step124 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21656 (v : Nat → Prop) (input : SourceCNF v) : v 1661 ∨ v 1533 ∨ v 1535 ∨ v 1536 ∨ v 1663 ∨ v 1664 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1661) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1533) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1535) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1536) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1663) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1664) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1534 := (Or.elim (step124 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21356 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21657 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 558) ∨ v 1997 ∨ v 1999 ∨ v 2000 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 558 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1997) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1999) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2000) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1998) := (Or.elim (step1400 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step150 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21658 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 702) ∨ v 1997 ∨ v 1999 ∨ v 2000 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 702 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1997) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1999) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2000) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1998) := (Or.elim (step1696 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step150 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21659 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1198) ∨ v 1997 ∨ v 1999 ∨ v 2000 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1198 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1997) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1999) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2000) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1998) := (Or.elim (step2360 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step150 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21660 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1498) ∨ v 1997 ∨ v 1999 ∨ v 2000 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1498 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1997) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1999) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2000) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1998) := (Or.elim (step2600 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step150 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21661 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1598) ∨ v 1997 ∨ v 1999 ∨ v 2000 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1598 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1997) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1999) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2000) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1998) := (Or.elim (step2668 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step150 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21662 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1870) ∨ v 1997 ∨ v 1999 ∨ v 2000 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1870 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1997) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1999) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2000) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1998) := (Or.elim (step2752 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step150 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21663 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1918) ∨ v 1997 ∨ v 1999 ∨ v 2000 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1918 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1997) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1999) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2000) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1998) := (Or.elim (step2772 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step150 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21664 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 288) ∨ v 677 ∨ v 678 ∨ v 679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 288 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 680) := (Or.elim (step670 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step61 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21665 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 320) ∨ v 677 ∨ v 678 ∨ v 679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 320 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 680) := (Or.elim (step766 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step61 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21666 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 408) ∨ v 677 ∨ v 678 ∨ v 679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 408 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 680) := (Or.elim (step1022 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step61 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21667 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 544) ∨ v 677 ∨ v 678 ∨ v 679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 544 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 680) := (Or.elim (step1358 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step61 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21668 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 600) ∨ v 677 ∨ v 678 ∨ v 679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 600 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 680) := (Or.elim (step1470 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step61 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21669 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 672) ∨ v 677 ∨ v 678 ∨ v 679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 672 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 680) := (Or.elim (step1602 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step61 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21670 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1056) ∨ v 677 ∨ v 678 ∨ v 679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1056 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 680) := (Or.elim (step1650 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step61 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21671 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1632) ∨ v 677 ∨ v 678 ∨ v 679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1632 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 680) := (Or.elim (step1654 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step61 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))
end Pair154Certificate
