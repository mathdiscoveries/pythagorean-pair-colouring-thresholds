/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part517

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22358 (v : Nat → Prop) (input : SourceCNF v) : v 1597 ∨ v 1197 ∨ v 1199 ∨ v 1200 ∨ v 1599 ∨ v 1600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1597) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1599) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1600) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1198) := (Or.elim (step22029 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22359 (v : Nat → Prop) (input : SourceCNF v) : v 1260 ∨ v 1197 ∨ v 1199 ∨ v 1200 ∨ v 1257 ∨ v 1259 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1260) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1257) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1259) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1198) := (Or.elim (step22132 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22360 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 155) ∨ v 1005 ∨ v 1006 ∨ v 1008 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 155 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1005) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1006) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1007) := (Or.elim (step261 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step86 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22361 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 255) ∨ v 1005 ∨ v 1006 ∨ v 1008 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 255 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1005) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1006) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1007) := (Or.elim (step597 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step86 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22362 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 419) ∨ v 1005 ∨ v 1006 ∨ v 1008 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 419 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1005) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1006) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1007) := (Or.elim (step1073 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step86 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22363 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 755) ∨ v 1005 ∨ v 1006 ∨ v 1008 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 755 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1005) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1006) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1007) := (Or.elim (step1765 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step86 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22364 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 959) ∨ v 1005 ∨ v 1006 ∨ v 1008 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 959 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1005) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1006) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1007) := (Or.elim (step2081 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step86 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22365 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1039) ∨ v 1005 ∨ v 1006 ∨ v 1008 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1039 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1005) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1006) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1007) := (Or.elim (step2133 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step86 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22366 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1091) ∨ v 1005 ∨ v 1006 ∨ v 1008 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1091 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1005) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1006) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1007) := (Or.elim (step2137 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step86 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22367 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1099) ∨ v 1005 ∨ v 1006 ∨ v 1008 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1099 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1005) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1006) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1007) := (Or.elim (step2141 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step86 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22368 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1259) ∨ v 1005 ∨ v 1006 ∨ v 1008 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1259 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1005) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1006) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1007) := (Or.elim (step2145 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step86 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22369 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1343) ∨ v 1005 ∨ v 1006 ∨ v 1008 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1343 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1005) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1006) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1007) := (Or.elim (step2149 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step86 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22370 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1679) ∨ v 1005 ∨ v 1006 ∨ v 1008 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1679 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1005) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1006) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1007) := (Or.elim (step2157 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step86 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22371 (v : Nat → Prop) (input : SourceCNF v) : v 1390 ∨ v 1005 ∨ v 1006 ∨ v 1008 ∨ v 1389 ∨ v 1392 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1390) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1005) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1006) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1389) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1392) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1007) := (Or.elim (step21175 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step86 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22372 (v : Nat → Prop) (input : SourceCNF v) : v 1018 ∨ v 1005 ∨ v 1006 ∨ v 1008 ∨ v 1017 ∨ v 1020 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1018) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1005) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1006) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1017) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1007) := (Or.elim (step22181 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step86 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22374 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 191) ∨ v 237 ∨ v 238 ∨ v 240 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 191 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 237) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 238) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 240) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 239) := (Or.elim (step385 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step16 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22375 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 319) ∨ v 237 ∨ v 238 ∨ v 240 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 319 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 237) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 238) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 240) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 239) := (Or.elim (step517 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step16 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22376 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 347) ∨ v 237 ∨ v 238 ∨ v 240 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 347 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 237) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 238) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 240) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 239) := (Or.elim (step521 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step16 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22377 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 363) ∨ v 237 ∨ v 238 ∨ v 240 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 363 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 237) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 238) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 240) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 239) := (Or.elim (step525 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step16 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22378 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 399) ∨ v 237 ∨ v 238 ∨ v 240 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 399 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 237) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 238) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 240) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 239) := (Or.elim (step529 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step16 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22379 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 575) ∨ v 237 ∨ v 238 ∨ v 240 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 575 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 237) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 238) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 240) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 239) := (Or.elim (step533 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step16 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22380 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 699) ∨ v 237 ∨ v 238 ∨ v 240 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 699 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 237) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 238) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 240) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 239) := (Or.elim (step541 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step16 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22381 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 739) ∨ v 237 ∨ v 238 ∨ v 240 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 739 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 237) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 238) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 240) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 239) := (Or.elim (step545 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step16 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22382 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 883) ∨ v 237 ∨ v 238 ∨ v 240 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 883 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 237) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 238) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 240) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 239) := (Or.elim (step549 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step16 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
