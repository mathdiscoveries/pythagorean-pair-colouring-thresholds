/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part513

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22260 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 958) ∨ v 397 ∨ v 399 ∨ v 400 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 958 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 399) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 400) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 398) := (Or.elim (step1000 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step34 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22261 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1038) ∨ v 397 ∨ v 399 ∨ v 400 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1038 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 399) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 400) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 398) := (Or.elim (step1004 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step34 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22262 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1978) ∨ v 397 ∨ v 399 ∨ v 400 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1978 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 399) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 400) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 398) := (Or.elim (step1008 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step34 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22264 (v : Nat → Prop) (input : SourceCNF v) : v 579 ∨ v 397 ∨ v 399 ∨ v 400 ∨ v 577 ∨ v 580 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 579) := fun z => denied (Or.inl z)
  have h1 : (¬ v 397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 399) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 400) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 577) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 580) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 398 := (Or.elim (step34 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21879 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22265 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 156) ∨ v 317 ∨ v 318 ∨ v 319 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 156 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 319) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 320) := (Or.elim (step258 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step25 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22266 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 240) ∨ v 317 ∨ v 318 ∨ v 319 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 240 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 319) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 320) := (Or.elim (step518 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step25 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22267 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 256) ∨ v 317 ∨ v 318 ∨ v 319 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 256 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 319) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 320) := (Or.elim (step586 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step25 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22268 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 336) ∨ v 317 ∨ v 318 ∨ v 319 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 336 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 319) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 320) := (Or.elim (step750 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step25 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22269 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 400) ∨ v 317 ∨ v 318 ∨ v 319 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 400 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 319) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 320) := (Or.elim (step754 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step25 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22270 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 464) ∨ v 317 ∨ v 318 ∨ v 319 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 464 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 319) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 320) := (Or.elim (step758 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step25 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22271 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 600) ∨ v 317 ∨ v 318 ∨ v 319 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 600 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 319) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 320) := (Or.elim (step762 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step25 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22272 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 768) ∨ v 317 ∨ v 318 ∨ v 319 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 768 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 319) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 320) := (Or.elim (step770 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step25 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22273 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 832) ∨ v 317 ∨ v 318 ∨ v 319 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 832 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 319) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 320) := (Or.elim (step774 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step25 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22274 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1260) ∨ v 317 ∨ v 318 ∨ v 319 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1260 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 319) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 320) := (Or.elim (step778 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step25 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22275 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1584) ∨ v 317 ∨ v 318 ∨ v 319 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1584 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 319) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 320) := (Or.elim (step786 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step25 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22276 (v : Nat → Prop) (input : SourceCNF v) : v 677 ∨ v 317 ∨ v 318 ∨ v 319 ∨ v 678 ∨ v 679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 677) := fun z => denied (Or.inl z)
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 319) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 678) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 679) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 320) := (Or.elim (step21665 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step25 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22277 (v : Nat → Prop) (input : SourceCNF v) : v 190 ∨ v 189 ∨ v 191 ∨ v 317 ∨ v 318 ∨ v 319 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 190) := fun z => denied (Or.inl z)
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 317) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 319) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 320) := (Or.elim (step22056 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step25 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22278 (v : Nat → Prop) (input : SourceCNF v) : v 1298 ∨ v 317 ∨ v 318 ∨ v 319 ∨ v 1297 ∨ v 1299 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1298) := fun z => denied (Or.inl z)
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 319) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1297) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1299) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 320 := (Or.elim (step25 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step22223 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22279 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 142) ∨ v 417 ∨ v 419 ∨ v 420 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 142 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 418) := (Or.elim (step236 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step37 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22280 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 250) ∨ v 417 ∨ v 419 ∨ v 420 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 250 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 418) := (Or.elim (step568 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step37 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22281 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 334) ∨ v 417 ∨ v 419 ∨ v 420 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 334 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 418) := (Or.elim (step796 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step37 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22282 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 350) ∨ v 417 ∨ v 419 ∨ v 420 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 350 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 418) := (Or.elim (step864 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step37 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22283 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 474) ∨ v 417 ∨ v 419 ∨ v 420 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 474 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 418) := (Or.elim (step1052 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step37 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22284 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 558) ∨ v 417 ∨ v 419 ∨ v 420 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 558 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 419) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 418) := (Or.elim (step1056 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step37 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
