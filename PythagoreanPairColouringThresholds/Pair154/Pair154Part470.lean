/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part469

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21132 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1406) ∨ v 1477 ∨ v 1479 ∨ v 1480 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1406 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1479) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1480) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1478) := (Or.elim (step2516 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step120 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21133 (v : Nat → Prop) (input : SourceCNF v) : v 1224 ∨ v 1221 ∨ v 1223 ∨ v 1477 ∨ v 1479 ∨ v 1480 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1224) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1477) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1479) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1480) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1478 := (Or.elim (step120 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21126 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step21134 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 479) ∨ v 1397 ∨ v 1398 ∨ v 1400 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 479 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1398) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1400) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1399 := (Or.elim (step113 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1233 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21135 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 839) ∨ v 1397 ∨ v 1398 ∨ v 1400 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 839 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1398) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1400) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1399) := (Or.elim (step1933 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step113 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21137 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1343) ∨ v 1397 ∨ v 1398 ∨ v 1400 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1343 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1398) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1400) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1399) := (Or.elim (step2457 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step113 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21138 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1479) ∨ v 1397 ∨ v 1398 ∨ v 1400 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1479 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1398) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1400) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1399) := (Or.elim (step2505 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step113 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21139 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 537) ∨ v 1406 ∨ v 1407 ∨ v 1408 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 537 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1406) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1407) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1408) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1405) := (Or.elim (step1347 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step115 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21140 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1053) ∨ v 1406 ∨ v 1407 ∨ v 1408 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1053 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1406) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1407) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1408) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1405) := (Or.elim (step2211 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step115 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21141 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1477) ∨ v 1406 ∨ v 1407 ∨ v 1408 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1477 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1406) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1407) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1408) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1405) := (Or.elim (step2515 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step115 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21142 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1505) ∨ v 1406 ∨ v 1407 ∨ v 1408 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1505 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1406) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1407) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1408) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1405) := (Or.elim (step2519 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step115 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21143 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1677) ∨ v 1406 ∨ v 1407 ∨ v 1408 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1677 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1406) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1407) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1408) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1405) := (Or.elim (step2523 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step115 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21144 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1757) ∨ v 1406 ∨ v 1407 ∨ v 1408 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1757 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1406) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1407) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1408) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1405) := (Or.elim (step2527 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step115 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21145 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 175) ∨ v 1937 ∨ v 1938 ∨ v 1940 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 175 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1937) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1938) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1940) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1939) := (Or.elim (step337 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step147 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21146 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1299) ∨ v 1937 ∨ v 1938 ∨ v 1940 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1299 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1937) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1938) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1940) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1939) := (Or.elim (step2445 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step147 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21147 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1439) ∨ v 1937 ∨ v 1938 ∨ v 1940 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1439 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1937) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1938) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1940) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1939 := (Or.elim (step147 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2581 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21148 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1903) ∨ v 1937 ∨ v 1938 ∨ v 1940 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1903 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1937) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1938) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1940) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1939) := (Or.elim (step2765 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step147 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21149 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 319) ∨ v 461 ∨ v 462 ∨ v 464 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 319 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 461) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 462) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 464) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 463) := (Or.elim (step757 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step40 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21150 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 335) ∨ v 461 ∨ v 462 ∨ v 464 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 335 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 461) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 462) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 464) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 463 := (Or.elim (step40 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step805 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21153 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 893) ∨ v 1902 ∨ v 1903 ∨ v 1904 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 893 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1902) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1903) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1904) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1901) := (Or.elim (step2003 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step144 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21154 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1425) ∨ v 1902 ∨ v 1903 ∨ v 1904 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1425 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1902) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1903) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1904) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1901) := (Or.elim (step2539 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step144 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21155 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1677) ∨ v 1902 ∨ v 1903 ∨ v 1904 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1677 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1902) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1903) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1904) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1901) := (Or.elim (step2699 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step144 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21156 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1917) ∨ v 1902 ∨ v 1903 ∨ v 1904 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1917 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1902) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1903) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1904) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1901) := (Or.elim (step2759 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step144 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21157 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1937) ∨ v 1902 ∨ v 1903 ∨ v 1904 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1937 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1902) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1903) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1904) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1901) := (Or.elim (step2763 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step144 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21158 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 165) ∨ v 1758 ∨ v 1759 ∨ v 1760 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 165 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1758) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1759) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1760) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1757) := (Or.elim (step311 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step137 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
