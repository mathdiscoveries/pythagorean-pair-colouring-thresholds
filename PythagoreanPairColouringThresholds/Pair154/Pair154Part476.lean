/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part475

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21305 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 677) ∨ v 542 ∨ v 543 ∨ v 544 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 677 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 542) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 543) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 544) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 541) := (Or.elim (step1355 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step50 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21306 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1017) ∨ v 542 ∨ v 543 ∨ v 544 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1017 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 542) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 543) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 544) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 541) := (Or.elim (step1359 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step50 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21307 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1089) ∨ v 542 ∨ v 543 ∨ v 544 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1089 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 542) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 543) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 544) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 541) := (Or.elim (step1363 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step50 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21308 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1217) ∨ v 542 ∨ v 543 ∨ v 544 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1217 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 542) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 543) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 544) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 541 := (Or.elim (step50 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1367 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21309 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 223) ∨ v 1557 ∨ v 1558 ∨ v 1560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 223 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1557) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1558) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1559) := (Or.elim (step501 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step126 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21310 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 383) ∨ v 1557 ∨ v 1558 ∨ v 1560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 383 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1557) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1558) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1559) := (Or.elim (step965 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step126 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21311 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 599) ∨ v 1557 ∨ v 1558 ∨ v 1560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 599 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1557) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1558) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1559) := (Or.elim (step1485 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step126 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21313 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 831) ∨ v 1557 ∨ v 1558 ∨ v 1560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 831 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1557) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1558) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1559) := (Or.elim (step1917 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step126 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21314 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 935) ∨ v 1557 ∨ v 1558 ∨ v 1560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 935 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1557) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1558) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1559) := (Or.elim (step2069 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step126 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21315 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1247) ∨ v 1557 ∨ v 1558 ∨ v 1560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1247 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1557) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1558) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1559) := (Or.elim (step2397 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step126 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21316 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1343) ∨ v 1557 ∨ v 1558 ∨ v 1560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1343 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1557) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1558) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1559) := (Or.elim (step2473 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step126 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21317 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1439) ∨ v 1557 ∨ v 1558 ∨ v 1560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1439 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1557) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1558) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1559) := (Or.elim (step2561 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step126 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21319 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1727) ∨ v 1557 ∨ v 1558 ∨ v 1560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1727 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1557) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1558) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1559) := (Or.elim (step2637 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step126 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21320 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1767) ∨ v 1557 ∨ v 1558 ∨ v 1560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1767 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1557) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1558) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1559) := (Or.elim (step2641 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step126 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21321 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 238) ∨ v 737 ∨ v 739 ∨ v 740 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 238 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 737) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 739) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 740) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 738) := (Or.elim (step544 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step65 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21322 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 414) ∨ v 737 ∨ v 739 ∨ v 740 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 414 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 737) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 739) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 740) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 738) := (Or.elim (step1036 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step65 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21323 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 610) ∨ v 737 ∨ v 739 ∨ v 740 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 610 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 737) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 739) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 740) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 738) := (Or.elim (step1488 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step65 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21324 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 698) ∨ v 737 ∨ v 739 ∨ v 740 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 698 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 737) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 739) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 740) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 738) := (Or.elim (step1660 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step65 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21325 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 702) ∨ v 737 ∨ v 739 ∨ v 740 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 702 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 737) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 739) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 740) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 738) := (Or.elim (step1676 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step65 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21326 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1922) ∨ v 737 ∨ v 739 ∨ v 740 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1922 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 737) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 739) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 740) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 738) := (Or.elim (step1752 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step65 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21328 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 219) ∨ v 173 ∨ v 174 ∨ v 176 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 219 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 173) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 174) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 176) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 175) := (Or.elim (step321 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step8 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21329 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 467) ∨ v 173 ∨ v 174 ∨ v 176 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 467 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 173) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 174) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 176) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 175) := (Or.elim (step325 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step8 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21330 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 499) ∨ v 173 ∨ v 174 ∨ v 176 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 499 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 173) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 174) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 176) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 175) := (Or.elim (step329 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step8 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21331 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 959) ∨ v 173 ∨ v 174 ∨ v 176 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 959 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 173) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 174) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 176) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 175 := (Or.elim (step8 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step333 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))
end Pair154Certificate
