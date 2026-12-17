/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part512

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22236 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 417) ∨ v 1090 ∨ v 1091 ∨ v 1092 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 417 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1090) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1091) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1092) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1089) := (Or.elim (step1075 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step94 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22237 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 717) ∨ v 1090 ∨ v 1091 ∨ v 1092 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 717 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1090) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1091) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1092) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1089) := (Or.elim (step1723 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step94 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22238 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1005) ∨ v 1090 ∨ v 1091 ∨ v 1092 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1005 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1090) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1091) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1092) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1089) := (Or.elim (step2135 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step94 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22239 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1037) ∨ v 1090 ∨ v 1091 ∨ v 1092 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1037 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1090) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1091) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1092) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1089) := (Or.elim (step2171 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step94 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22240 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1217) ∨ v 1090 ∨ v 1091 ∨ v 1092 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1217 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1090) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1091) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1092) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1089) := (Or.elim (step2243 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step94 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22241 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1453) ∨ v 1090 ∨ v 1091 ∨ v 1092 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1453 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1090) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1091) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1092) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1089) := (Or.elim (step2247 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step94 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22242 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1505) ∨ v 1090 ∨ v 1091 ∨ v 1092 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1505 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1090) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1091) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1092) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1089) := (Or.elim (step2251 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step94 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22243 (v : Nat → Prop) (input : SourceCNF v) : v 544 ∨ v 542 ∨ v 543 ∨ v 1090 ∨ v 1091 ∨ v 1092 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 544) := fun z => denied (Or.inl z)
  have h1 : (¬ v 542) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 543) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1090) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1091) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1092) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1089 := (Or.elim (step94 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21307 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step22244 (v : Nat → Prop) (input : SourceCNF v) : v 1820 ∨ v 1090 ∨ v 1091 ∨ v 1092 ∨ v 1818 ∨ v 1819 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1820) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1090) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1091) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1092) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1818) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1819) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1089) := (Or.elim (step22117 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step94 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22245 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 319) ∨ v 829 ∨ v 830 ∨ v 832 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 319 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 829) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 830) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 832) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 831) := (Or.elim (step773 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step74 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22246 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 419) ∨ v 829 ∨ v 830 ∨ v 832 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 419 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 829) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 830) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 832) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 831) := (Or.elim (step1069 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step74 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22247 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1039) ∨ v 829 ∨ v 830 ∨ v 832 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1039 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 829) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 830) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 832) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 831) := (Or.elim (step1905 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step74 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22248 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1223) ∨ v 829 ∨ v 830 ∨ v 832 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1223 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 829) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 830) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 832) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 831) := (Or.elim (step1909 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step74 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22249 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1479) ∨ v 829 ∨ v 830 ∨ v 832 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1479 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 829) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 830) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 832) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 831) := (Or.elim (step1913 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step74 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22250 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1767) ∨ v 829 ∨ v 830 ∨ v 832 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1767 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 829) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 830) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 832) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 831) := (Or.elim (step1921 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step74 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22251 (v : Nat → Prop) (input : SourceCNF v) : v 1558 ∨ v 829 ∨ v 830 ∨ v 832 ∨ v 1557 ∨ v 1560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1558) := fun z => denied (Or.inl z)
  have h1 : (¬ v 829) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 830) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 832) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1557) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1560) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 831 := (Or.elim (step74 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21313 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22252 (v : Nat → Prop) (input : SourceCNF v) : v 621 ∨ v 622 ∨ v 624 ∨ v 829 ∨ v 830 ∨ v 832 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 621) := fun z => denied (Or.inl z)
  have h1 : (¬ v 622) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 829) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 830) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 832) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 831) := (Or.elim (step22071 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step74 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22253 (v : Nat → Prop) (input : SourceCNF v) : v 766 ∨ v 765 ∨ v 768 ∨ v 829 ∨ v 830 ∨ v 832 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 766) := fun z => denied (Or.inl z)
  have h1 : (¬ v 765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 768) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 829) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 830) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 832) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 831 := (Or.elim (step74 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step22141 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step22254 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 238) ∨ v 397 ∨ v 399 ∨ v 400 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 238 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 399) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 400) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 398) := (Or.elim (step528 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step34 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22255 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 298) ∨ v 397 ∨ v 399 ∨ v 400 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 298 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 399) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 400) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 398) := (Or.elim (step692 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step34 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22256 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 318) ∨ v 397 ∨ v 399 ∨ v 400 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 318 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 399) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 400) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 398) := (Or.elim (step752 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step34 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22257 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 382) ∨ v 397 ∨ v 399 ∨ v 400 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 382 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 399) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 400) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 398) := (Or.elim (step924 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step34 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22258 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 418) ∨ v 397 ∨ v 399 ∨ v 400 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 418 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 399) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 400) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 398) := (Or.elim (step988 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step34 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22259 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 498) ∨ v 397 ∨ v 399 ∨ v 400 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 498 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 399) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 400) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 398) := (Or.elim (step992 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step34 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
