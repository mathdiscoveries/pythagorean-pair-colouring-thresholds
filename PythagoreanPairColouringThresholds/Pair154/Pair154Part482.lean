/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part481

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21466 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 191) ∨ v 405 ∨ v 406 ∨ v 408 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 191 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 405) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 406) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 408) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 407) := (Or.elim (step401 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step35 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21467 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 359) ∨ v 405 ∨ v 406 ∨ v 408 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 359 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 405) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 406) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 408) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 407) := (Or.elim (step889 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step35 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21468 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 543) ∨ v 405 ∨ v 406 ∨ v 408 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 543 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 405) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 406) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 408) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 407) := (Or.elim (step1017 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step35 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21469 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 679) ∨ v 405 ∨ v 406 ∨ v 408 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 679 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 405) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 406) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 408) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 407) := (Or.elim (step1021 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step35 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21470 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1119) ∨ v 405 ∨ v 406 ∨ v 408 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1119 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 405) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 406) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 408) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 407) := (Or.elim (step1025 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step35 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21471 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 671) ∨ v 1425 ∨ v 1426 ∨ v 1428 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 671 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1425) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1426) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1428) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1427) := (Or.elim (step1637 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step116 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21472 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1259) ∨ v 1425 ∨ v 1426 ∨ v 1428 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1259 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1425) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1426) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1428) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1427) := (Or.elim (step2413 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step116 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21473 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1359) ∨ v 1425 ∨ v 1426 ∨ v 1428 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1359 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1425) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1426) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1428) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1427) := (Or.elim (step2485 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step116 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21474 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1439) ∨ v 1425 ∨ v 1426 ∨ v 1428 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1439 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1425) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1426) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1428) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1427) := (Or.elim (step2533 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step116 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21475 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1459) ∨ v 1425 ∨ v 1426 ∨ v 1428 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1459 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1425) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1426) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1428) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1427) := (Or.elim (step2537 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step116 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21476 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1903) ∨ v 1425 ∨ v 1426 ∨ v 1428 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1903 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1425) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1426) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1428) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1427) := (Or.elim (step2541 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step116 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21477 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2027) ∨ v 1425 ∨ v 1426 ∨ v 1428 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2027 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1425) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1426) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1428) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1427 := (Or.elim (step116 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2549 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21478 (v : Nat → Prop) (input : SourceCNF v) : v 1972 ∨ v 1425 ∨ v 1426 ∨ v 1428 ∨ v 1969 ∨ v 1970 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1972) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1425) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1426) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1428) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1969) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1970) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1427) := (Or.elim (step21367 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step116 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21479 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 501) ∨ v 1798 ∨ v 1799 ∨ v 1800 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 501 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1798) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1799) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1800) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1797) := (Or.elim (step1267 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step141 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21480 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 957) ∨ v 1798 ∨ v 1799 ∨ v 1800 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 957 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1798) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1799) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1800) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1797) := (Or.elim (step2119 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step141 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21481 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1077) ∨ v 1798 ∨ v 1799 ∨ v 1800 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1077 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1798) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1799) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1800) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1797) := (Or.elim (step2231 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step141 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21482 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1117) ∨ v 1798 ∨ v 1799 ∨ v 1800 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1117 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1798) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1799) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1800) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1797) := (Or.elim (step2279 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step141 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21483 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1437) ∨ v 1798 ∨ v 1799 ∨ v 1800 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1437 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1798) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1799) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1800) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1797) := (Or.elim (step2567 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step141 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21485 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2037) ∨ v 1798 ∨ v 1799 ∨ v 1800 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2037 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1798) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1799) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1800) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1797 := (Or.elim (step141 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2735 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21486 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 255) ∨ v 2037 ∨ v 2038 ∨ v 2040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 255 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2037) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2038) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 2039) := (Or.elim (step605 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step154 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21487 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 311) ∨ v 2037 ∨ v 2038 ∨ v 2040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 311 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2037) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2038) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 2039) := (Or.elim (step745 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step154 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21488 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 863) ∨ v 2037 ∨ v 2038 ∨ v 2040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 863 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2037) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2038) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 2039) := (Or.elim (step1965 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step154 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21489 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 959) ∨ v 2037 ∨ v 2038 ∨ v 2040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 959 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2037) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2038) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 2039) := (Or.elim (step2125 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step154 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21490 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1087) ∨ v 2037 ∨ v 2038 ∨ v 2040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1087 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2037) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2038) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 2039) := (Or.elim (step2241 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step154 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
