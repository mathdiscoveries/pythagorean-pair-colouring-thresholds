/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part509

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22163 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 670) ∨ v 777 ∨ v 779 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 670 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 778) := (Or.elim (step1608 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22164 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 718) ∨ v 777 ∨ v 779 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 718 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 778) := (Or.elim (step1704 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22165 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 754) ∨ v 777 ∨ v 779 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 754 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 778) := (Or.elim (step1760 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22166 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 862) ∨ v 777 ∨ v 779 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 862 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 778) := (Or.elim (step1808 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22167 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1038) ∨ v 777 ∨ v 779 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1038 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 778) := (Or.elim (step1816 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22168 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1298) ∨ v 777 ∨ v 779 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1298 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 778) := (Or.elim (step1820 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22169 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1778) ∨ v 777 ∨ v 779 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1778 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 778) := (Or.elim (step1828 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22170 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1870) ∨ v 777 ∨ v 779 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1870 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 778) := (Or.elim (step1832 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22171 (v : Nat → Prop) (input : SourceCNF v) : v 2025 ∨ v 777 ∨ v 779 ∨ v 780 ∨ v 2027 ∨ v 2028 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 2025) := fun z => denied (Or.inl z)
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 2027) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 2028) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 778 := (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21179 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22172 (v : Nat → Prop) (input : SourceCNF v) : v 415 ∨ v 413 ∨ v 416 ∨ v 777 ∨ v 779 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 415) := fun z => denied (Or.inl z)
  have h1 : (¬ v 413) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 416) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 777) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 778 := (Or.elim (step69 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21499 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step22173 (v : Nat → Prop) (input : SourceCNF v) : v 884 ∨ v 777 ∨ v 779 ∨ v 780 ∨ v 881 ∨ v 883 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 884) := fun z => denied (Or.inl z)
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 881) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 883) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 778) := (Or.elim (step21538 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22174 (v : Nat → Prop) (input : SourceCNF v) : v 1597 ∨ v 777 ∨ v 779 ∨ v 780 ∨ v 1599 ∨ v 1600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1597) := fun z => denied (Or.inl z)
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1599) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1600) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 778 := (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step22027 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22175 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 127) ∨ v 1017 ∨ v 1018 ∨ v 1020 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 127 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1017) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1018) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1019) := (Or.elim (step173 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step87 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22176 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 155) ∨ v 1017 ∨ v 1018 ∨ v 1020 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 155 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1017) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1018) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1019) := (Or.elim (step265 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step87 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22177 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 479) ∨ v 1017 ∨ v 1018 ∨ v 1020 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 479 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1017) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1018) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1019) := (Or.elim (step1221 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step87 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22178 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 543) ∨ v 1017 ∨ v 1018 ∨ v 1020 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 543 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1017) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1018) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1019) := (Or.elim (step1361 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step87 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22179 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 611) ∨ v 1017 ∨ v 1018 ∨ v 1020 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 611 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1017) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1018) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1019) := (Or.elim (step1497 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step87 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22180 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 923) ∨ v 1017 ∨ v 1018 ∨ v 1020 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 923 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1017) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1018) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1019) := (Or.elim (step2029 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step87 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22181 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1007) ∨ v 1017 ∨ v 1018 ∨ v 1020 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1007 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1017) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1018) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1019) := (Or.elim (step2129 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step87 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22183 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1583) ∨ v 1017 ∨ v 1018 ∨ v 1020 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1583 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1017) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1018) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1019) := (Or.elim (step2165 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step87 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22184 (v : Nat → Prop) (input : SourceCNF v) : v 816 ∨ v 813 ∨ v 814 ∨ v 1017 ∨ v 1018 ∨ v 1020 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 816) := fun z => denied (Or.inl z)
  have h1 : (¬ v 813) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 814) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1017) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1018) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1019 := (Or.elim (step87 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21547 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step22185 (v : Nat → Prop) (input : SourceCNF v) : v 1700 ∨ v 1017 ∨ v 1018 ∨ v 1020 ∨ v 1697 ∨ v 1698 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1700) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1017) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1018) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1697) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1019) := (Or.elim (step21870 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step87 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22186 (v : Nat → Prop) (input : SourceCNF v) : v 430 ∨ v 429 ∨ v 432 ∨ v 1017 ∨ v 1018 ∨ v 1020 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 430) := fun z => denied (Or.inl z)
  have h1 : (¬ v 429) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 432) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1017) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1018) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1019) := (Or.elim (step22001 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step87 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22187 (v : Nat → Prop) (input : SourceCNF v) : v 900 ∨ v 897 ∨ v 898 ∨ v 1017 ∨ v 1018 ∨ v 1020 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 900) := fun z => denied (Or.inl z)
  have h1 : (¬ v 897) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 898) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1017) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1018) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1019) := (Or.elim (step22152 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step87 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h5 tail))))))))
end Pair154Certificate
