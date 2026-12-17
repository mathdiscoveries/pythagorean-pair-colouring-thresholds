/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part493

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21770 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1397) ∨ v 1118 ∨ v 1119 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1397 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1119) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1117) := (Or.elim (step2267 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step96 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21771 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1401) ∨ v 1118 ∨ v 1119 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1401 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1119) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1117) := (Or.elim (step2271 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step96 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21772 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1765) ∨ v 1118 ∨ v 1119 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1765 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1119) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1117) := (Or.elim (step2275 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step96 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21773 (v : Nat → Prop) (input : SourceCNF v) : v 1798 ∨ v 1118 ∨ v 1119 ∨ v 1120 ∨ v 1799 ∨ v 1800 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1798) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1119) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1799) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1800) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1117 := (Or.elim (step96 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21482 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21774 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 206) ∨ v 657 ∨ v 659 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 206 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 659) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 660) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 658) := (Or.elim (step448 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step58 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21775 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 350) ∨ v 657 ∨ v 659 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 350 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 659) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 660) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 658) := (Or.elim (step868 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step58 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21776 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 394) ∨ v 657 ∨ v 659 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 394 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 659) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 660) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 658) := (Or.elim (step972 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step58 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21777 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 526) ∨ v 657 ∨ v 659 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 526 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 659) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 660) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 658) := (Or.elim (step1296 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step58 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21778 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 574) ∨ v 657 ∨ v 659 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 574 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 659) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 660) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 658) := (Or.elim (step1416 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step58 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21779 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 746) ∨ v 657 ∨ v 659 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 746 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 659) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 660) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 658) := (Or.elim (step1572 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step58 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21780 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 878) ∨ v 657 ∨ v 659 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 878 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 659) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 660) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 658) := (Or.elim (step1576 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step58 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21781 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1118) ∨ v 657 ∨ v 659 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1118 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 659) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 660) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 658) := (Or.elim (step1584 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step58 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21782 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1298) ∨ v 657 ∨ v 659 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1298 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 659) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 660) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 658) := (Or.elim (step1588 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step58 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21783 (v : Nat → Prop) (input : SourceCNF v) : v 1715 ∨ v 657 ∨ v 659 ∨ v 660 ∨ v 1713 ∨ v 1716 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1715) := fun z => denied (Or.inl z)
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 659) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 660) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1713) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1716) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 658 := (Or.elim (step58 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21221 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21784 (v : Nat → Prop) (input : SourceCNF v) : v 1581 ∨ v 657 ∨ v 659 ∨ v 660 ∨ v 1583 ∨ v 1584 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1581) := fun z => denied (Or.inl z)
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 659) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 660) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1583) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1584) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 658) := (Or.elim (step21509 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step58 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21785 (v : Nat → Prop) (input : SourceCNF v) : v 1099 ∨ v 657 ∨ v 659 ∨ v 660 ∨ v 1097 ∨ v 1100 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1099) := fun z => denied (Or.inl z)
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 659) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 660) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1097) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1100) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 658) := (Or.elim (step21529 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step58 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21786 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 165) ∨ v 598 ∨ v 599 ∨ v 600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 165 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 598) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 597) := (Or.elim (step307 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step54 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21787 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 317) ∨ v 598 ∨ v 599 ∨ v 600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 317 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 598) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 597) := (Or.elim (step759 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step54 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21788 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 477) ∨ v 598 ∨ v 599 ∨ v 600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 477 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 598) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 597) := (Or.elim (step1199 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step54 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21789 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 573) ∨ v 598 ∨ v 599 ∨ v 600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 573 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 598) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 597) := (Or.elim (step1407 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step54 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21790 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 677) ∨ v 598 ∨ v 599 ∨ v 600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 677 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 598) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 597) := (Or.elim (step1467 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step54 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21791 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 797) ∨ v 598 ∨ v 599 ∨ v 600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 797 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 598) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 597) := (Or.elim (step1471 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step54 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21792 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 997) ∨ v 598 ∨ v 599 ∨ v 600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 997 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 598) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 597) := (Or.elim (step1475 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step54 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21793 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1437) ∨ v 598 ∨ v 599 ∨ v 600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1437 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 598) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 597 := (Or.elim (step54 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1479 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))
end Pair154Certificate
