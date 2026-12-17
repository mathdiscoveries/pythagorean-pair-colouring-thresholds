/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part487

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21622 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 240) ∨ v 345 ∨ v 346 ∨ v 347 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 240 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 345) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 346) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 347) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 348) := (Or.elim (step522 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step28 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21623 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 252) ∨ v 345 ∨ v 346 ∨ v 347 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 252 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 345) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 346) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 347) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 348) := (Or.elim (step566 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step28 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21624 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 464) ∨ v 345 ∨ v 346 ∨ v 347 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 464 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 345) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 346) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 347) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 348) := (Or.elim (step850 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step28 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21625 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 580) ∨ v 345 ∨ v 346 ∨ v 347 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 580 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 345) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 346) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 347) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 348) := (Or.elim (step854 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step28 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21626 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1664) ∨ v 345 ∨ v 346 ∨ v 347 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1664 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 345) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 346) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 347) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 348 := (Or.elim (step28 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step858 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21627 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1700) ∨ v 345 ∨ v 346 ∨ v 347 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1700 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 345) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 346) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 347) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 348) := (Or.elim (step862 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step28 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21628 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 259) ∨ v 285 ∨ v 286 ∨ v 288 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 259 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 285) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 286) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 288) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 287) := (Or.elim (step609 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step21 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21629 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 299) ∨ v 285 ∨ v 286 ∨ v 288 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 299 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 285) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 286) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 288) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 287) := (Or.elim (step641 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step21 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21631 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 359) ∨ v 285 ∨ v 286 ∨ v 288 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 359 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 285) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 286) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 288) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 287) := (Or.elim (step649 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step21 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21632 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 479) ∨ v 285 ∨ v 286 ∨ v 288 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 479 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 285) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 286) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 288) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 287) := (Or.elim (step657 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step21 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21633 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 539) ∨ v 285 ∨ v 286 ∨ v 288 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 539 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 285) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 286) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 288) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 287) := (Or.elim (step661 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step21 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21634 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 611) ∨ v 285 ∨ v 286 ∨ v 288 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 611 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 285) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 286) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 288) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 287) := (Or.elim (step665 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step21 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21635 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 679) ∨ v 285 ∨ v 286 ∨ v 288 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 679 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 285) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 286) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 288) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 287) := (Or.elim (step669 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step21 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21636 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1279) ∨ v 285 ∨ v 286 ∨ v 288 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1279 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 285) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 286) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 288) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 287) := (Or.elim (step677 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step21 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21637 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1715) ∨ v 285 ∨ v 286 ∨ v 288 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1715 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 285) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 286) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 288) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 287) := (Or.elim (step681 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step21 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21638 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1739) ∨ v 285 ∨ v 286 ∨ v 288 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1739 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 285) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 286) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 288) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 287) := (Or.elim (step685 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step21 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21639 (v : Nat → Prop) (input : SourceCNF v) : v 384 ∨ v 285 ∨ v 286 ∨ v 288 ∨ v 381 ∨ v 382 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 384) := fun z => denied (Or.inl z)
  have h1 : (¬ v 285) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 286) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 288) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 381) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 382) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 287) := (Or.elim (step21593 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step21 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21640 (v : Nat → Prop) (input : SourceCNF v) : v 837 ∨ v 285 ∨ v 286 ∨ v 288 ∨ v 838 ∨ v 840 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 837) := fun z => denied (Or.inl z)
  have h1 : (¬ v 285) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 286) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 288) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 838) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 840) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 287 := (Or.elim (step21 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21611 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21641 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 249) ∨ v 862 ∨ v 863 ∨ v 864 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 249 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 862) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 863) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 864) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 861) := (Or.elim (step571 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step76 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21642 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 357) ∨ v 862 ∨ v 863 ∨ v 864 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 357 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 862) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 863) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 864) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 861) := (Or.elim (step899 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step76 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21643 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 777) ∨ v 862 ∨ v 863 ∨ v 864 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 777 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 862) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 863) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 864) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 861) := (Or.elim (step1807 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step76 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21644 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 897) ∨ v 862 ∨ v 863 ∨ v 864 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 897 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 862) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 863) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 864) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 861) := (Or.elim (step1943 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step76 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21645 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 933) ∨ v 862 ∨ v 863 ∨ v 864 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 933 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 862) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 863) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 864) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 861) := (Or.elim (step1947 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step76 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21646 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1077) ∨ v 862 ∨ v 863 ∨ v 864 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1077 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 862) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 863) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 864) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 861) := (Or.elim (step1951 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step76 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
