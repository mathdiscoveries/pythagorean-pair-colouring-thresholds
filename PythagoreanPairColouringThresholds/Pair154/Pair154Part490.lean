/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part489

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21672 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1768) ∨ v 677 ∨ v 678 ∨ v 679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1768 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 680) := (Or.elim (step1658 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step61 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21673 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 528) ∨ v 1537 ∨ v 1538 ∨ v 1539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 528 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1539) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1540) := (Or.elim (step1326 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step125 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21674 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 720) ∨ v 1537 ∨ v 1538 ∨ v 1539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 720 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1539) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1540) := (Or.elim (step1734 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step125 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21675 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 924) ∨ v 1537 ∨ v 1538 ∨ v 1539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 924 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1539) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1540) := (Or.elim (step2042 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step125 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21676 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1232) ∨ v 1537 ∨ v 1538 ∨ v 1539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1232 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1539) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1540) := (Or.elim (step2382 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step125 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21677 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1344) ∨ v 1537 ∨ v 1538 ∨ v 1539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1344 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1539) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1540) := (Or.elim (step2470 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step125 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21678 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1700) ∨ v 1537 ∨ v 1538 ∨ v 1539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1700 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1539) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1540 := (Or.elim (step125 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step2634 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21680 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 429) ∨ v 1918 ∨ v 1919 ∨ v 1920 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 429 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1918) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1919) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1920) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1917) := (Or.elim (step1115 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step145 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21681 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 557) ∨ v 1918 ∨ v 1919 ∨ v 1920 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 557 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1918) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1919) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1920) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1917) := (Or.elim (step1395 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step145 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21682 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 797) ∨ v 1918 ∨ v 1919 ∨ v 1920 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 797 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1918) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1919) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1920) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1917) := (Or.elim (step1879 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step145 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21683 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 933) ∨ v 1918 ∨ v 1919 ∨ v 1920 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 933 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1918) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1919) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1920) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1917) := (Or.elim (step2071 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step145 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21684 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1149) ∨ v 1918 ∨ v 1919 ∨ v 1920 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1149 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1918) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1919) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1920) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1917) := (Or.elim (step2307 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step145 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21685 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1437) ∨ v 1918 ∨ v 1919 ∨ v 1920 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1437 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1918) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1919) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1920) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1917) := (Or.elim (step2571 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step145 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21686 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1533) ∨ v 1918 ∨ v 1919 ∨ v 1920 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1533 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1918) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1919) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1920) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1917) := (Or.elim (step2627 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step145 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21687 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1997) ∨ v 1918 ∨ v 1919 ∨ v 1920 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1997 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1918) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1919) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1920) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1917) := (Or.elim (step2771 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step145 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21688 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2013) ∨ v 1918 ∨ v 1919 ∨ v 1920 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2013 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1918) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1919) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1920) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1917) := (Or.elim (step2775 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step145 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21689 (v : Nat → Prop) (input : SourceCNF v) : v 1904 ∨ v 1902 ∨ v 1903 ∨ v 1918 ∨ v 1919 ∨ v 1920 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1904) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1902) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1903) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1918) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1919) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1920) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1917 := (Or.elim (step145 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21156 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step21690 (v : Nat → Prop) (input : SourceCNF v) : v 1924 ∨ v 1918 ∨ v 1919 ∨ v 1920 ∨ v 1922 ∨ v 1923 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1924) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1918) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1919) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1920) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1922) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1923) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1917) := (Or.elim (step21465 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step145 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21691 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 396) ∨ v 669 ∨ v 670 ∨ v 671 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 396 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 669) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 672) := (Or.elim (step978 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step59 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21692 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 504) ∨ v 669 ∨ v 670 ∨ v 671 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 504 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 669) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 672) := (Or.elim (step1258 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step59 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21693 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 640) ∨ v 669 ∨ v 670 ∨ v 671 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 640 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 669) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 672) := (Or.elim (step1542 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step59 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21694 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 700) ∨ v 669 ∨ v 670 ∨ v 671 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 700 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 669) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 672) := (Or.elim (step1606 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step59 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21695 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 780) ∨ v 669 ∨ v 670 ∨ v 671 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 780 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 669) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 672) := (Or.elim (step1610 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step59 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21696 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 840) ∨ v 669 ∨ v 670 ∨ v 671 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 840 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 669) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 670) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 672) := (Or.elim (step1614 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step59 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))
end Pair154Certificate
