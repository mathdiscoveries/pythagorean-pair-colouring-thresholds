/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part702

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step27172 (v : Nat → Prop) (input : SourceCNF v) : v 318 ∨ v 317 ∨ (¬ v 336) := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 318) := fun z => denied (Or.inl z)
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : v 336 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr z)))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 319) := (Or.elim (step781 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22268 v input) (fun z => (False.elim (z h2))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (u1 tail))))))))

theorem step27173 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 400) ∨ v 317 ∨ v 318 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 400 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 319) := (Or.elim (step781 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22269 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u1 tail))))))))

theorem step27174 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 464) ∨ v 317 ∨ v 318 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 464 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 319) := (Or.elim (step781 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22270 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u1 tail))))))))

theorem step27175 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 600) ∨ v 317 ∨ v 318 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 600 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 319) := (Or.elim (step781 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22271 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u1 tail))))))))

theorem step27176 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 768) ∨ v 317 ∨ v 318 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 768 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 319) := (Or.elim (step781 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22272 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u1 tail))))))))

theorem step27177 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 832) ∨ v 317 ∨ v 318 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 832 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 319) := (Or.elim (step781 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22273 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u1 tail))))))))

theorem step27178 (v : Nat → Prop) (input : SourceCNF v) : v 318 ∨ v 317 ∨ (¬ v 1260) := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 318) := fun z => denied (Or.inl z)
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : v 1260 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr z)))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 319) := (Or.elim (step781 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22274 v input) (fun z => (False.elim (z h2))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (u1 tail))))))))

theorem step27179 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1584) ∨ v 317 ∨ v 318 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1584 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 319) := (Or.elim (step781 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22275 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u1 tail))))))))

theorem step27180 (v : Nat → Prop) (input : SourceCNF v) : v 679 ∨ v 317 ∨ v 318 ∨ v 677 ∨ v 678 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 679) := fun z => denied (Or.inl z)
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 677) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 678) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 319) := (Or.elim (step781 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22276 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h0 tail))))))))))))

theorem step27181 (v : Nat → Prop) (input : SourceCNF v) : v 191 ∨ v 189 ∨ v 190 ∨ v 317 ∨ v 318 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 191) := fun z => denied (Or.inl z)
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 190) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 317) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 319) := (Or.elim (step781 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22277 v input) (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (u1 tail))))))))))))

theorem step27182 (v : Nat → Prop) (input : SourceCNF v) : v 1038 ∨ (¬ v 253) ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1038) := fun z => denied (Or.inl z)
  have h1 : v 253 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22294 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27183 (v : Nat → Prop) (input : SourceCNF v) : v 1038 ∨ (¬ v 397) ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1038) := fun z => denied (Or.inl z)
  have h1 : v 397 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22295 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27184 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 525) ∨ v 1038 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 525 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22296 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27185 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 621) ∨ v 1038 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 621 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22297 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27186 (v : Nat → Prop) (input : SourceCNF v) : v 1040 ∨ (¬ v 777) ∨ v 1038 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1040) := fun z => denied (Or.inl z)
  have h1 : v 777 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1038) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22298 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step27187 (v : Nat → Prop) (input : SourceCNF v) : v 1038 ∨ (¬ v 829) ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1038) := fun z => denied (Or.inl z)
  have h1 : v 829 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22299 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27188 (v : Nat → Prop) (input : SourceCNF v) : v 1038 ∨ (¬ v 893) ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1038) := fun z => denied (Or.inl z)
  have h1 : v 893 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22300 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27189 (v : Nat → Prop) (input : SourceCNF v) : v 1038 ∨ (¬ v 1005) ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1038) := fun z => denied (Or.inl z)
  have h1 : v 1005 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22301 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27191 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1505) ∨ v 1038 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1505 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1038) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22303 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27192 (v : Nat → Prop) (input : SourceCNF v) : v 1038 ∨ v 1040 ∨ v 1150 ∨ v 1151 ∨ v 1152 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1038) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1040) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1150) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1152) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22304 v input) (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))))))

theorem step27193 (v : Nat → Prop) (input : SourceCNF v) : v 1040 ∨ v 958 ∨ v 959 ∨ v 960 ∨ v 1038 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1040) := fun z => denied (Or.inl z)
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1038) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22305 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h0 tail))))))))))))

theorem step27194 (v : Nat → Prop) (input : SourceCNF v) : v 1038 ∨ v 1040 ∨ v 1090 ∨ v 1091 ∨ v 1092 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1038) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1040) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1090) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1091) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1092) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22306 v input) (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (h4 tail))))))))))))

theorem step27195 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 218) ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 218 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22343 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27196 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 334) ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 334 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22344 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))
end Pair154Certificate
