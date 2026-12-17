/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part700

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step27119 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 669) ∨ v 1118 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 669 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1119) := (Or.elim (step2265 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21766 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27120 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 837) ∨ v 1118 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 837 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1119) := (Or.elim (step2265 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21767 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27121 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 893) ∨ v 1118 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 893 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1119) := (Or.elim (step2265 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21768 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27123 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1397) ∨ v 1118 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1397 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1119) := (Or.elim (step2265 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21770 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27124 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1401) ∨ v 1118 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1401 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1119) := (Or.elim (step2265 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21771 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27125 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1765) ∨ v 1118 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1765 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1119) := (Or.elim (step2265 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21772 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27126 (v : Nat → Prop) (input : SourceCNF v) : v 1799 ∨ v 1118 ∨ v 1120 ∨ v 1798 ∨ v 1800 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1799) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1798) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1800) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1119) := (Or.elim (step2265 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21773 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h4 tail))))))))))))

theorem step27127 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 206) ∨ v 657 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 206 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 660) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 659) := (Or.elim (step1589 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21774 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27128 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 350) ∨ v 657 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 350 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 660) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 659) := (Or.elim (step1589 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21775 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27129 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 394) ∨ v 657 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 394 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 660) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 659) := (Or.elim (step1589 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21776 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27130 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 526) ∨ v 657 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 526 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 660) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 659) := (Or.elim (step1589 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21777 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27131 (v : Nat → Prop) (input : SourceCNF v) : v 660 ∨ (¬ v 574) ∨ v 657 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 660) := fun z => denied (Or.inl z)
  have h1 : v 574 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 657) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 659) := (Or.elim (step1589 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21778 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step27132 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 746) ∨ v 657 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 746 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 660) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 659) := (Or.elim (step1589 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21779 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27133 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 878) ∨ v 657 ∨ v 660 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 878 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 660) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 659) := (Or.elim (step1589 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21780 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27134 (v : Nat → Prop) (input : SourceCNF v) : v 657 ∨ v 660 ∨ (¬ v 1118) := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 657) := fun z => denied (Or.inl z)
  have h1 : (¬ v 660) := fun z => denied (Or.inr (Or.inl z))
  have h2 : v 1118 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr z)))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 659) := (Or.elim (step1589 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21781 v input) (fun z => (False.elim (z h2))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h1 tail))))))))

theorem step27137 (v : Nat → Prop) (input : SourceCNF v) : v 1583 ∨ v 657 ∨ v 660 ∨ v 1581 ∨ v 1584 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1583) := fun z => denied (Or.inl z)
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 660) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1581) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1584) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 659) := (Or.elim (step1589 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21784 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h4 tail))))))))))))

theorem step27138 (v : Nat → Prop) (input : SourceCNF v) : v 1100 ∨ v 657 ∨ v 660 ∨ v 1097 ∨ v 1099 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1100) := fun z => denied (Or.inl z)
  have h1 : (¬ v 657) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 660) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1097) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1099) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 659) := (Or.elim (step1589 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21785 v input) (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (h0 tail))))))))))))

theorem step27139 (v : Nat → Prop) (input : SourceCNF v) : v 500 ∨ v 497 ∨ v 498 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 500) := fun z => denied (Or.inl z)
  have h1 : (¬ v 497) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 498) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  exact (Or.elim (step21802 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step27140 (v : Nat → Prop) (input : SourceCNF v) : v 1440 ∨ v 1437 ∨ v 1438 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1440) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  exact (Or.elim (step21920 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step27141 (v : Nat → Prop) (input : SourceCNF v) : v 142 ∨ v 141 ∨ v 144 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 142) := fun z => denied (Or.inl z)
  have h1 : (¬ v 141) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 144) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  exact (Or.elim (step21964 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27142 (v : Nat → Prop) (input : SourceCNF v) : v 1260 ∨ (¬ v 318) ∨ v 1257 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1260) := fun z => denied (Or.inl z)
  have h1 : v 318 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1257) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1259) := (Or.elim (step2409 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22126 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step27143 (v : Nat → Prop) (input : SourceCNF v) : v 1257 ∨ (¬ v 430) ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1257) := fun z => denied (Or.inl z)
  have h1 : v 430 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1259) := (Or.elim (step2409 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22127 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27144 (v : Nat → Prop) (input : SourceCNF v) : v 1257 ∨ (¬ v 670) ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1257) := fun z => denied (Or.inl z)
  have h1 : v 670 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1259) := (Or.elim (step2409 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22128 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27145 (v : Nat → Prop) (input : SourceCNF v) : v 1257 ∨ (¬ v 754) ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1257) := fun z => denied (Or.inl z)
  have h1 : v 754 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1259) := (Or.elim (step2409 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22129 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))
end Pair154Certificate
