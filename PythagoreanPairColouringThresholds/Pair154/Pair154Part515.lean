/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part514

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22285 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 698) ∨ v 417 ∨ v 419 ∨ v 420 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 698 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 418) := (Or.elim (step1064 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step37 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22286 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 830) ∨ v 417 ∨ v 419 ∨ v 420 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 830 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 418) := (Or.elim (step1068 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step37 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22287 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1006) ∨ v 417 ∨ v 419 ∨ v 420 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1006 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 418) := (Or.elim (step1072 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step37 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22288 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1090) ∨ v 417 ∨ v 419 ∨ v 420 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1090 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 418 := (Or.elim (step37 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1076 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step22289 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1438) ∨ v 417 ∨ v 419 ∨ v 420 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1438 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 418) := (Or.elim (step1080 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step37 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22290 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1498) ∨ v 417 ∨ v 419 ∨ v 420 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1498 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 418) := (Or.elim (step1084 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step37 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22291 (v : Nat → Prop) (input : SourceCNF v) : v 223 ∨ v 221 ∨ v 224 ∨ v 417 ∨ v 419 ∨ v 420 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 223) := fun z => denied (Or.inl z)
  have h1 : (¬ v 221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 224) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 417) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 418) := (Or.elim (step21858 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step37 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22292 (v : Nat → Prop) (input : SourceCNF v) : v 579 ∨ v 417 ∨ v 419 ∨ v 420 ∨ v 577 ∨ v 580 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 579) := fun z => denied (Or.inl z)
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 577) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 580) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 418) := (Or.elim (step21880 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step37 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22293 (v : Nat → Prop) (input : SourceCNF v) : v 399 ∨ v 397 ∨ v 400 ∨ v 417 ∨ v 419 ∨ v 420 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 399) := fun z => denied (Or.inl z)
  have h1 : (¬ v 397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 400) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 417) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 418) := (Or.elim (step22258 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step37 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22294 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 253) ∨ v 1038 ∨ v 1039 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 253 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1039) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1037) := (Or.elim (step599 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step88 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22295 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 397) ∨ v 1038 ∨ v 1039 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 397 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1039) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1037) := (Or.elim (step1003 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step88 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22296 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 525) ∨ v 1038 ∨ v 1039 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 525 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1039) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1037) := (Or.elim (step1311 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step88 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22297 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 621) ∨ v 1038 ∨ v 1039 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 621 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1039) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1037) := (Or.elim (step1519 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step88 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22298 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 777) ∨ v 1038 ∨ v 1039 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 777 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1039) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1037) := (Or.elim (step1815 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step88 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22299 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 829) ∨ v 1038 ∨ v 1039 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 829 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1039) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1037) := (Or.elim (step1903 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step88 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22300 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 893) ∨ v 1038 ∨ v 1039 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 893 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1039) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1037) := (Or.elim (step1983 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step88 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22301 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1005) ∨ v 1038 ∨ v 1039 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1005 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1039) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1037) := (Or.elim (step2131 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step88 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22302 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1297) ∨ v 1038 ∨ v 1039 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1297 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1039) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1037) := (Or.elim (step2179 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step88 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22303 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1505) ∨ v 1038 ∨ v 1039 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1505 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1039) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1037) := (Or.elim (step2183 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step88 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22304 (v : Nat → Prop) (input : SourceCNF v) : v 1152 ∨ v 1038 ∨ v 1039 ∨ v 1040 ∨ v 1150 ∨ v 1151 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1152) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1039) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1150) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1037) := (Or.elim (step21889 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step88 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22305 (v : Nat → Prop) (input : SourceCNF v) : v 960 ∨ v 958 ∨ v 959 ∨ v 1038 ∨ v 1039 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 960) := fun z => denied (Or.inl z)
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1038) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1039) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1037 := (Or.elim (step88 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step22209 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step22306 (v : Nat → Prop) (input : SourceCNF v) : v 1090 ∨ v 1038 ∨ v 1039 ∨ v 1040 ∨ v 1091 ∨ v 1092 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1090) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1039) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1091) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1092) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1037) := (Or.elim (step22239 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step88 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22307 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 165) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 165 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step303 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22308 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 237) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 237 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step531 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
