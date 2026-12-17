/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part511

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22212 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1197) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1197 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step2095 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22213 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1277) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1277 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step2099 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22214 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1389) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1389 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step2103 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22215 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1453) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1453 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step2107 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22216 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1597) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1597 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step2115 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22217 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2037) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2037 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step2123 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22218 (v : Nat → Prop) (input : SourceCNF v) : v 510 ∨ v 511 ∨ v 512 ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 510) := fun z => denied (Or.inl z)
  have h1 : (¬ v 511) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 512) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 958) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 957) := (Or.elim (step21120 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22219 (v : Nat → Prop) (input : SourceCNF v) : v 1459 ∨ v 958 ∨ v 959 ∨ v 960 ∨ v 1458 ∨ v 1460 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1459) := fun z => denied (Or.inl z)
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1458) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1460) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 957 := (Or.elim (step84 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21391 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22220 (v : Nat → Prop) (input : SourceCNF v) : v 1798 ∨ v 958 ∨ v 959 ∨ v 960 ∨ v 1799 ∨ v 1800 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1798) := fun z => denied (Or.inl z)
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1799) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1800) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 957) := (Or.elim (step21480 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22221 (v : Nat → Prop) (input : SourceCNF v) : v 467 ∨ v 466 ∨ v 468 ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 467) := fun z => denied (Or.inl z)
  have h1 : (¬ v 466) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 468) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 958) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 957) := (Or.elim (step21725 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22222 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 144) ∨ v 1297 ∨ v 1298 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 144 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1300) := (Or.elim (step246 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step108 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22223 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 320) ∨ v 1297 ∨ v 1298 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 320 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1300) := (Or.elim (step782 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step108 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22224 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 500) ∨ v 1297 ∨ v 1298 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 500 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1300) := (Or.elim (step1250 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step108 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22225 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 660) ∨ v 1297 ∨ v 1298 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 660 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1300) := (Or.elim (step1590 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step108 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22226 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 780) ∨ v 1297 ∨ v 1298 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 780 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1300) := (Or.elim (step1822 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step108 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22227 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 816) ∨ v 1297 ∨ v 1298 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 816 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1300) := (Or.elim (step1898 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step108 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22228 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1040) ∨ v 1297 ∨ v 1298 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1040 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1300) := (Or.elim (step2182 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step108 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22229 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1120) ∨ v 1297 ∨ v 1298 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1120 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1300) := (Or.elim (step2266 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step108 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22230 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1200) ∨ v 1297 ∨ v 1298 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1200 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1300) := (Or.elim (step2338 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step108 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22231 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1248) ∨ v 1297 ∨ v 1298 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1248 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1300) := (Or.elim (step2394 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step108 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22232 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1260) ∨ v 1297 ∨ v 1298 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1260 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1300) := (Or.elim (step2410 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step108 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22233 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1440) ∨ v 1297 ∨ v 1298 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1440 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1300) := (Or.elim (step2442 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step108 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22234 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1940) ∨ v 1297 ∨ v 1298 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1940 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1300) := (Or.elim (step2446 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step108 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22235 (v : Nat → Prop) (input : SourceCNF v) : v 362 ∨ v 361 ∨ v 363 ∨ v 1297 ∨ v 1298 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 362) := fun z => denied (Or.inl z)
  have h1 : (¬ v 361) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 363) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1297) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1298) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1300) := (Or.elim (step21337 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step108 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (u0 tail))))))))
end Pair154Certificate
