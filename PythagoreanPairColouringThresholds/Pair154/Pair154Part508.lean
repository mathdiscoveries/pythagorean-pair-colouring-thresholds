/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part507

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22114 (v : Nat → Prop) (input : SourceCNF v) : v 1538 ∨ v 1341 ∨ v 1342 ∨ v 1343 ∨ v 1537 ∨ v 1539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1538) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1341) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1537) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1539) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1344) := (Or.elim (step21677 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step110 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22115 (v : Nat → Prop) (input : SourceCNF v) : v 1277 ∨ v 1278 ∨ v 1279 ∨ v 1341 ∨ v 1342 ∨ v 1343 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1277) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1278) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1279) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1341) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1344) := (Or.elim (step21910 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step110 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22116 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 621) ∨ v 1818 ∨ v 1819 ∨ v 1820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 621 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1818) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1819) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1820) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1817) := (Or.elim (step1527 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step142 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22117 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1089) ∨ v 1818 ∨ v 1819 ∨ v 1820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1089 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1818) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1819) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1820) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1817) := (Or.elim (step2255 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step142 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22118 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1197) ∨ v 1818 ∨ v 1819 ∨ v 1820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1197 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1818) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1819) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1820) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1817) := (Or.elim (step2355 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step142 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22119 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1453) ∨ v 1818 ∨ v 1819 ∨ v 1820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1453 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1818) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1819) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1820) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1817) := (Or.elim (step2591 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step142 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22120 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1677) ∨ v 1818 ∨ v 1819 ∨ v 1820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1677 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1818) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1819) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1820) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1817) := (Or.elim (step2695 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step142 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22121 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2013) ∨ v 1818 ∨ v 1819 ∨ v 1820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2013 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1818) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1819) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1820) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1817) := (Or.elim (step2743 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step142 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22122 (v : Nat → Prop) (input : SourceCNF v) : v 1924 ∨ v 1818 ∨ v 1819 ∨ v 1820 ∨ v 1922 ∨ v 1923 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1924) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1818) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1819) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1820) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1922) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1923) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1817 := (Or.elim (step142 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21464 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step22123 (v : Nat → Prop) (input : SourceCNF v) : v 923 ∨ v 922 ∨ v 924 ∨ v 1818 ∨ v 1819 ∨ v 1820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 923) := fun z => denied (Or.inl z)
  have h1 : (¬ v 922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 924) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1818) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1819) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1820) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1817) := (Or.elim (step21761 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step142 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22124 (v : Nat → Prop) (input : SourceCNF v) : v 448 ∨ v 446 ∨ v 447 ∨ v 1818 ∨ v 1819 ∨ v 1820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 448) := fun z => denied (Or.inl z)
  have h1 : (¬ v 446) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 447) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1818) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1819) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1820) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1817) := (Or.elim (step21956 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step142 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22125 (v : Nat → Prop) (input : SourceCNF v) : v 699 ∨ v 698 ∨ v 700 ∨ v 1818 ∨ v 1819 ∨ v 1820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 699) := fun z => denied (Or.inl z)
  have h1 : (¬ v 698) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 700) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1818) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1819) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1820) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1817 := (Or.elim (step142 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step22084 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step22126 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 318) ∨ v 1257 ∨ v 1259 ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 318 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1259) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1258) := (Or.elim (step776 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step105 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22127 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 430) ∨ v 1257 ∨ v 1259 ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 430 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1259) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1258) := (Or.elim (step1112 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step105 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22128 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 670) ∨ v 1257 ∨ v 1259 ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 670 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1259) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1258) := (Or.elim (step1632 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step105 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22129 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 754) ∨ v 1257 ∨ v 1259 ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 754 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1259) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1258) := (Or.elim (step1772 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step105 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22130 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1006) ∨ v 1257 ∨ v 1259 ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1006 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1259) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1258) := (Or.elim (step2144 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step105 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22131 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1054) ∨ v 1257 ∨ v 1259 ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1054 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1259) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1258) := (Or.elim (step2204 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step105 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22132 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1198) ∨ v 1257 ∨ v 1259 ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1198 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1259) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1258) := (Or.elim (step2332 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step105 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22133 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1298) ∨ v 1257 ∨ v 1259 ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1298 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1259) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1258 := (Or.elim (step105 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2408 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step22134 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1426) ∨ v 1257 ∨ v 1259 ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1426 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1259) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1258) := (Or.elim (step2412 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step105 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22135 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1678) ∨ v 1257 ∨ v 1259 ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1678 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1259) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1258) := (Or.elim (step2416 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step105 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22136 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1738) ∨ v 1257 ∨ v 1259 ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1738 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1259) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1258) := (Or.elim (step2420 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step105 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22137 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 223) ∨ v 765 ∨ v 766 ∨ v 768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 223 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 766) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 767) := (Or.elim (step493 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step68 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
