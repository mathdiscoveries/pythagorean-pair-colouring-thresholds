/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part486

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21595 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 415) ∨ v 381 ∨ v 382 ∨ v 384 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 415 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 381) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 382) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 384) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 383) := (Or.elim (step929 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step32 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21596 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 479) ∨ v 381 ∨ v 382 ∨ v 384 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 479 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 381) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 382) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 384) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 383) := (Or.elim (step933 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step32 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21598 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 639) ∨ v 381 ∨ v 382 ∨ v 384 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 639 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 381) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 382) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 384) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 383) := (Or.elim (step941 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step32 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21599 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 719) ∨ v 381 ∨ v 382 ∨ v 384 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 719 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 381) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 382) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 384) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 383) := (Or.elim (step945 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step32 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21601 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1119) ∨ v 381 ∨ v 382 ∨ v 384 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1119 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 381) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 382) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 384) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 383 := (Or.elim (step32 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step957 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21602 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1511) ∨ v 381 ∨ v 382 ∨ v 384 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1511 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 381) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 382) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 384) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 383) := (Or.elim (step961 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step32 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21603 (v : Nat → Prop) (input : SourceCNF v) : v 1558 ∨ v 381 ∨ v 382 ∨ v 384 ∨ v 1557 ∨ v 1560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1558) := fun z => denied (Or.inl z)
  have h1 : (¬ v 381) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 382) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 384) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1557) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1560) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 383) := (Or.elim (step21310 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step32 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21604 (v : Nat → Prop) (input : SourceCNF v) : v 816 ∨ v 381 ∨ v 382 ∨ v 384 ∨ v 813 ∨ v 814 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 816) := fun z => denied (Or.inl z)
  have h1 : (¬ v 381) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 382) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 384) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 813) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 814) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 383) := (Or.elim (step21543 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step32 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21605 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 156) ∨ v 205 ∨ v 206 ∨ v 207 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 156 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 205) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 206) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 207) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 208) := (Or.elim (step250 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step13 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21606 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 192) ∨ v 205 ∨ v 206 ∨ v 207 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 192 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 205) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 206) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 207) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 208) := (Or.elim (step378 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step13 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21607 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 260) ∨ v 205 ∨ v 206 ∨ v 207 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 260 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 205) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 206) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 207) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 208) := (Or.elim (step446 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step13 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21608 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 660) ∨ v 205 ∨ v 206 ∨ v 207 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 660 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 205) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 206) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 207) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 208) := (Or.elim (step450 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step13 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21609 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1344) ∨ v 205 ∨ v 206 ∨ v 207 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1344 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 205) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 206) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 207) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 208 := (Or.elim (step13 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step454 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21610 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1360) ∨ v 205 ∨ v 206 ∨ v 207 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1360 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 205) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 206) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 207) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 208) := (Or.elim (step458 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step13 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21611 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 287) ∨ v 837 ∨ v 838 ∨ v 840 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 287 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 837) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 838) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 840) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 839) := (Or.elim (step673 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step75 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21612 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 447) ∨ v 837 ∨ v 838 ∨ v 840 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 447 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 837) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 838) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 840) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 839) := (Or.elim (step1133 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step75 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21613 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 503) ∨ v 837 ∨ v 838 ∨ v 840 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 503 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 837) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 838) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 840) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 839) := (Or.elim (step1261 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step75 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21614 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 671) ∨ v 837 ∨ v 838 ∨ v 840 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 671 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 837) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 838) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 840) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 839) := (Or.elim (step1613 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step75 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21615 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 703) ∨ v 837 ∨ v 838 ∨ v 840 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 703 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 837) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 838) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 840) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 839) := (Or.elim (step1681 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step75 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21616 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 799) ∨ v 837 ∨ v 838 ∨ v 840 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 799 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 837) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 838) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 840) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 839) := (Or.elim (step1861 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step75 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21617 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1119) ∨ v 837 ∨ v 838 ∨ v 840 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1119 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 837) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 838) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 840) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 839) := (Or.elim (step1925 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step75 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21618 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1159) ∨ v 837 ∨ v 838 ∨ v 840 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1159 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 837) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 838) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 840) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 839) := (Or.elim (step1929 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step75 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21619 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1663) ∨ v 837 ∨ v 838 ∨ v 840 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1663 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 837) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 838) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 840) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 839) := (Or.elim (step1937 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step75 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21621 (v : Nat → Prop) (input : SourceCNF v) : v 1398 ∨ v 837 ∨ v 838 ∨ v 840 ∨ v 1397 ∨ v 1400 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1398) := fun z => denied (Or.inl z)
  have h1 : (¬ v 837) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 838) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 840) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1397) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1400) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 839) := (Or.elim (step21135 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step75 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
