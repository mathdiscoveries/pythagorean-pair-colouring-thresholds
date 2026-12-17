/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part479

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21412 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 219) ∨ v 1217 ∨ v 1218 ∨ v 1220 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 219 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1217) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1218) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1220) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1219) := (Or.elim (step469 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step101 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21413 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 543) ∨ v 1217 ∨ v 1218 ∨ v 1220 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 543 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1217) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1218) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1220) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1219) := (Or.elim (step1369 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step101 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21414 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 895) ∨ v 1217 ∨ v 1218 ∨ v 1220 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 895 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1217) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1218) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1220) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1219 := (Or.elim (step101 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1993 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21415 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1091) ∨ v 1217 ∨ v 1218 ∨ v 1220 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1091 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1217) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1218) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1220) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1219) := (Or.elim (step2245 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step101 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21416 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1199) ∨ v 1217 ∨ v 1218 ∨ v 1220 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1199 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1217) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1218) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1220) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1219) := (Or.elim (step2329 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step101 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21417 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 298) ∨ v 1229 ∨ v 1231 ∨ v 1232 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 298 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1229) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1231) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1232) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1230) := (Or.elim (step708 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step103 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21418 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 574) ∨ v 1229 ∨ v 1231 ∨ v 1232 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 574 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1229) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1231) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1232) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1230) := (Or.elim (step1440 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step103 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21419 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 922) ∨ v 1229 ∨ v 1231 ∨ v 1232 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 922 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1229) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1231) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1232) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1230) := (Or.elim (step2032 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step103 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21420 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1358) ∨ v 1229 ∨ v 1231 ∨ v 1232 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1358 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1229) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1231) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1232) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1230) := (Or.elim (step2376 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step103 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21421 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1538) ∨ v 1229 ∨ v 1231 ∨ v 1232 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1538 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1229) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1231) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1232) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1230) := (Or.elim (step2380 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step103 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21422 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1738) ∨ v 1229 ∨ v 1231 ∨ v 1232 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1738 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1229) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1231) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1232) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1230) := (Or.elim (step2384 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step103 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21423 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1978) ∨ v 1229 ∨ v 1231 ∨ v 1232 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1978 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1229) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1231) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1232) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1230 := (Or.elim (step103 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2388 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21424 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 288) ∨ v 609 ∨ v 610 ∨ v 611 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 288 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 609) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 610) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 611) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 612) := (Or.elim (step666 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step55 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21425 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 416) ∨ v 609 ∨ v 610 ∨ v 611 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 416 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 609) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 610) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 611) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 612) := (Or.elim (step1034 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step55 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21426 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 540) ∨ v 609 ∨ v 610 ∨ v 611 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 540 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 609) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 610) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 611) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 612) := (Or.elim (step1334 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step55 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21427 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 740) ∨ v 609 ∨ v 610 ∨ v 611 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 740 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 609) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 610) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 611) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 612) := (Or.elim (step1490 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step55 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21428 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 816) ∨ v 609 ∨ v 610 ∨ v 611 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 816 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 609) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 610) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 611) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 612) := (Or.elim (step1494 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step55 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21429 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1020) ∨ v 609 ∨ v 610 ∨ v 611 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1020 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 609) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 610) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 611) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 612) := (Or.elim (step1498 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step55 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21430 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1680) ∨ v 609 ∨ v 610 ∨ v 611 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1680 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 609) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 610) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 611) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 612 := (Or.elim (step55 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step1502 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21431 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 141) ∨ v 306 ∨ v 307 ∨ v 308 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 141 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 306) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 307) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 308) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 305) := (Or.elim (step227 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step23 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21432 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 337) ∨ v 306 ∨ v 307 ∨ v 308 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 337 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 306) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 307) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 308) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 305) := (Or.elim (step711 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step23 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21433 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1053) ∨ v 306 ∨ v 307 ∨ v 308 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1053 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 306) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 307) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 308) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 305) := (Or.elim (step715 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step23 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21434 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1097) ∨ v 306 ∨ v 307 ∨ v 308 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1097 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 306) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 307) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 308) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 305) := (Or.elim (step719 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step23 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21435 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1677) ∨ v 306 ∨ v 307 ∨ v 308 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1677 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 306) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 307) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 308) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 305) := (Or.elim (step723 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step23 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
