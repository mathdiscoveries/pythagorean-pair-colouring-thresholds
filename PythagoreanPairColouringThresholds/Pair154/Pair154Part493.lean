/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part492

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21746 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 336) ∨ v 537 ∨ v 538 ∨ v 539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 336 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 539) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 540) := (Or.elim (step810 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step49 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21747 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 432) ∨ v 537 ∨ v 538 ∨ v 539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 432 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 539) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 540) := (Or.elim (step1094 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step49 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21748 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 720) ∨ v 537 ∨ v 538 ∨ v 539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 720 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 539) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 540) := (Or.elim (step1338 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step49 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21749 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 900) ∨ v 537 ∨ v 538 ∨ v 539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 900 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 539) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 540) := (Or.elim (step1342 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step49 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21750 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1404) ∨ v 537 ∨ v 538 ∨ v 539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1404 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 539) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 540) := (Or.elim (step1346 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step49 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21751 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1408) ∨ v 537 ∨ v 538 ∨ v 539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1408 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 539) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 540) := (Or.elim (step1350 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step49 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21752 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1508) ∨ v 537 ∨ v 538 ∨ v 539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1508 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 539) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 540) := (Or.elim (step1354 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step49 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21753 (v : Nat → Prop) (input : SourceCNF v) : v 611 ∨ v 537 ∨ v 538 ∨ v 539 ∨ v 609 ∨ v 610 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 611) := fun z => denied (Or.inl z)
  have h1 : (¬ v 537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 539) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 609) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 610) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 540) := (Or.elim (step21426 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step49 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21754 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 429) ∨ v 922 ∨ v 923 ∨ v 924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 429 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 921) := (Or.elim (step1103 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step81 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21755 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 637) ∨ v 922 ∨ v 923 ∨ v 924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 637 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 921) := (Or.elim (step1547 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step81 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21756 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 877) ∨ v 922 ∨ v 923 ∨ v 924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 877 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 921) := (Or.elim (step1971 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step81 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21757 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1017) ∨ v 922 ∨ v 923 ∨ v 924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1017 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 921) := (Or.elim (step2027 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step81 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21758 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1229) ∨ v 922 ∨ v 923 ∨ v 924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1229 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 921) := (Or.elim (step2031 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step81 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21759 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1273) ∨ v 922 ∨ v 923 ∨ v 924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1273 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 921) := (Or.elim (step2035 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step81 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21760 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1537) ∨ v 922 ∨ v 923 ∨ v 924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1537 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 921) := (Or.elim (step2039 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step81 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21761 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1817) ∨ v 922 ∨ v 923 ∨ v 924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1817 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 921 := (Or.elim (step81 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2043 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21762 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 249) ∨ v 1118 ∨ v 1119 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 249 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1119) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1117) := (Or.elim (step579 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step96 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21763 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 381) ∨ v 1118 ∨ v 1119 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 381 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1119) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1117) := (Or.elim (step955 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step96 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21764 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 405) ∨ v 1118 ∨ v 1119 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 405 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1119) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1117) := (Or.elim (step1023 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step96 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21765 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 657) ∨ v 1118 ∨ v 1119 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 657 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1119) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1117) := (Or.elim (step1583 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step96 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21766 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 669) ∨ v 1118 ∨ v 1119 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 669 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1119) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1117) := (Or.elim (step1627 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step96 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21767 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 837) ∨ v 1118 ∨ v 1119 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 837 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1119) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1117) := (Or.elim (step1923 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step96 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21768 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 893) ∨ v 1118 ∨ v 1119 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 893 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1119) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1117) := (Or.elim (step1987 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step96 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21769 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1297) ∨ v 1118 ∨ v 1119 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1297 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1119) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1117) := (Or.elim (step2263 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step96 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
