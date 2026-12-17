/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part474

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21281 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 719) ∨ v 129 ∨ v 130 ∨ v 132 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 719 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 129) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 130) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 132) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 131) := (Or.elim (step193 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step2 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21282 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 126) ∨ v 517 ∨ v 519 ∨ v 520 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 126 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 517) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 519) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 520) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 518) := (Or.elim (step168 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step47 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21283 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 198) ∨ v 517 ∨ v 519 ∨ v 520 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 198 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 517) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 519) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 520) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 518) := (Or.elim (step424 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step47 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21284 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 310) ∨ v 517 ∨ v 519 ∨ v 520 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 310 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 517) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 519) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 520) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 518) := (Or.elim (step732 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step47 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21285 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 414) ∨ v 517 ∨ v 519 ∨ v 520 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 414 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 517) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 519) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 520) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 518) := (Or.elim (step1028 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step47 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21286 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 446) ∨ v 517 ∨ v 519 ∨ v 520 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 446 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 517) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 519) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 520) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 518) := (Or.elim (step1120 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step47 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21287 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 478) ∨ v 517 ∨ v 519 ∨ v 520 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 478 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 517) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 519) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 520) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 518) := (Or.elim (step1192 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step47 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21288 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 574) ∨ v 517 ∨ v 519 ∨ v 520 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 574 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 517) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 519) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 520) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 518 := (Or.elim (step47 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1288 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21289 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1246) ∨ v 517 ∨ v 519 ∨ v 520 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1246 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 517) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 519) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 520) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 518) := (Or.elim (step1292 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step47 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21290 (v : Nat → Prop) (input : SourceCNF v) : v 504 ∨ v 501 ∨ v 503 ∨ v 517 ∨ v 519 ∨ v 520 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 504) := fun z => denied (Or.inl z)
  have h1 : (¬ v 501) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 503) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 517) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 519) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 520) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 518) := (Or.elim (step21215 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step47 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21291 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 168) ∨ v 277 ∨ v 278 ∨ v 279 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 168 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 277) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 278) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 279) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 280) := (Or.elim (step302 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step20 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21292 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 224) ∨ v 277 ∨ v 278 ∨ v 279 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 224 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 277) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 278) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 279) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 280) := (Or.elim (step478 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step20 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21293 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 672) ∨ v 277 ∨ v 278 ∨ v 279 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 672 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 277) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 278) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 279) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 280) := (Or.elim (step630 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step20 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21294 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 960) ∨ v 277 ∨ v 278 ∨ v 279 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 960 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 277) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 278) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 279) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 280) := (Or.elim (step634 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step20 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21295 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1000) ∨ v 277 ∨ v 278 ∨ v 279 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1000 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 277) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 278) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 279) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 280) := (Or.elim (step638 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step20 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21296 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 221) ∨ v 474 ∨ v 475 ∨ v 476 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 221 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 474) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 475) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 476) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 473) := (Or.elim (step487 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step42 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21297 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 417) ∨ v 474 ∨ v 475 ∨ v 476 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 417 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 474) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 475) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 476) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 473) := (Or.elim (step1051 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step42 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21298 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 477) ∨ v 474 ∨ v 475 ∨ v 476 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 477 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 474) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 475) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 476) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 473) := (Or.elim (step1167 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step42 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21299 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 673) ∨ v 474 ∨ v 475 ∨ v 476 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 673 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 474) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 475) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 476) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 473) := (Or.elim (step1171 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step42 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21300 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1629) ∨ v 474 ∨ v 475 ∨ v 476 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1629 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 474) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 475) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 476) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 473) := (Or.elim (step1175 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step42 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21301 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1697) ∨ v 474 ∨ v 475 ∨ v 476 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1697 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 474) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 475) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 476) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 473 := (Or.elim (step42 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1179 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21302 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 253) ∨ v 542 ∨ v 543 ∨ v 544 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 253 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 542) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 543) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 544) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 541) := (Or.elim (step591 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step50 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21303 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 405) ∨ v 542 ∨ v 543 ∨ v 544 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 405 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 542) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 543) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 544) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 541) := (Or.elim (step1015 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step50 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21304 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 477) ∨ v 542 ∨ v 543 ∨ v 544 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 477 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 542) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 543) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 544) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 541) := (Or.elim (step1195 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step50 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
