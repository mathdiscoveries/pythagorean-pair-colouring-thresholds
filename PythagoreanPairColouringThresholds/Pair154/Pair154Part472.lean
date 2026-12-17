/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part471

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21190 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 364) ∨ v 137 ∨ v 138 ∨ v 139 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 364 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 137) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 138) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 139) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 140) := (Or.elim (step202 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step3 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21191 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 480) ∨ v 137 ∨ v 138 ∨ v 139 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 480 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 137) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 138) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 139) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 140) := (Or.elim (step206 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step3 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21192 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 500) ∨ v 137 ∨ v 138 ∨ v 139 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 500 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 137) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 138) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 139) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 140) := (Or.elim (step210 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step3 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21193 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 336) ∨ v 745 ∨ v 746 ∨ v 747 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 336 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 745) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 746) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 747) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 748) := (Or.elim (step818 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step66 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21194 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 352) ∨ v 745 ∨ v 746 ∨ v 747 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 352 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 745) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 746) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 747) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 748) := (Or.elim (step874 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step66 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21195 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 660) ∨ v 745 ∨ v 746 ∨ v 747 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 660 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 745) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 746) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 747) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 748 := (Or.elim (step66 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step1574 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21197 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 420) ∨ v 349 ∨ v 350 ∨ v 351 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 420 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 349) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 350) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 351) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 352) := (Or.elim (step866 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step29 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21198 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 660) ∨ v 349 ∨ v 350 ∨ v 351 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 660 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 349) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 350) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 351) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 352 := (Or.elim (step29 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step870 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21199 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 936) ∨ v 349 ∨ v 350 ∨ v 351 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 936 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 349) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 350) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 351) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 352) := (Or.elim (step878 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step29 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21200 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1000) ∨ v 349 ∨ v 350 ∨ v 351 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1000 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 349) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 350) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 351) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 352) := (Or.elim (step882 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step29 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21201 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1920) ∨ v 349 ∨ v 350 ∨ v 351 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1920 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 349) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 350) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 351) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 352) := (Or.elim (step886 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step29 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21202 (v : Nat → Prop) (input : SourceCNF v) : v 746 ∨ v 349 ∨ v 350 ∨ v 351 ∨ v 745 ∨ v 747 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 746) := fun z => denied (Or.inl z)
  have h1 : (¬ v 349) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 350) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 351) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 745) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 747) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 352) := (Or.elim (step21194 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step29 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21203 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 179) ∨ v 817 ∨ v 818 ∨ v 820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 179 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 817) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 818) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 820) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 819) := (Or.elim (step365 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step73 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21204 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 335) ∨ v 817 ∨ v 818 ∨ v 820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 335 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 817) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 818) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 820) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 819) := (Or.elim (step821 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step73 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21205 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 623) ∨ v 817 ∨ v 818 ∨ v 820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 623 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 817) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 818) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 820) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 819) := (Or.elim (step1513 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step73 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21207 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 799) ∨ v 817 ∨ v 818 ∨ v 820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 799 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 817) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 818) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 820) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 819 := (Or.elim (step73 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1857 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21209 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 240) ∨ v 125 ∨ v 126 ∨ v 127 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 240 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 125) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 126) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 127) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 128) := (Or.elim (step162 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step1 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21214 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 478) ∨ v 501 ∨ v 503 ∨ v 504 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 478 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 501) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 503) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 504) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 502) := (Or.elim (step1188 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step45 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21215 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 518) ∨ v 501 ∨ v 503 ∨ v 504 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 518 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 501) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 503) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 504) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 502) := (Or.elim (step1252 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step45 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21216 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 670) ∨ v 501 ∨ v 503 ∨ v 504 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 670 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 501) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 503) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 504) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 502 := (Or.elim (step45 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1256 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21217 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 838) ∨ v 501 ∨ v 503 ∨ v 504 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 838 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 501) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 503) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 504) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 502) := (Or.elim (step1260 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step45 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21218 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1726) ∨ v 501 ∨ v 503 ∨ v 504 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1726 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 501) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 503) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 504) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 502) := (Or.elim (step1264 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step45 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21221 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 658) ∨ v 1713 ∨ v 1715 ∨ v 1716 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 658 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1713) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1715) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1716) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1714 := (Or.elim (step134 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1596 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21225 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1583) ∨ v 1185 ∨ v 1186 ∨ v 1188 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1583 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1185) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1186) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1188) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1187) := (Or.elim (step2313 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step99 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
