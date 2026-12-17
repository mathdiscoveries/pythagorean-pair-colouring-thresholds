/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part473

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21255 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 350) ∨ v 997 ∨ v 999 ∨ v 1000 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 350 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 997) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 999) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1000) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 998) := (Or.elim (step880 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step85 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21256 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 598) ∨ v 997 ∨ v 999 ∨ v 1000 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 598 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 997) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 999) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1000) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 998) := (Or.elim (step1476 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step85 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21257 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 798) ∨ v 997 ∨ v 999 ∨ v 1000 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 798 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 997) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 999) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1000) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 998) := (Or.elim (step1864 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step85 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21258 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 934) ∨ v 997 ∨ v 999 ∨ v 1000 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 934 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 997) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 999) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1000) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 998) := (Or.elim (step2060 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step85 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21260 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 360) ∨ v 933 ∨ v 934 ∨ v 935 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 360 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 933) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 934) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 935) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 936) := (Or.elim (step906 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step83 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21262 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1000) ∨ v 933 ∨ v 934 ∨ v 935 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1000 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 933) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 934) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 935) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 936) := (Or.elim (step2062 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step83 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21263 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1248) ∨ v 933 ∨ v 934 ∨ v 935 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1248 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 933) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 934) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 935) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 936) := (Or.elim (step2066 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step83 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21264 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1560) ∨ v 933 ∨ v 934 ∨ v 935 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1560 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 933) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 934) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 935) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 936) := (Or.elim (step2070 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step83 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21265 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1920) ∨ v 933 ∨ v 934 ∨ v 935 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1920 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 933) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 934) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 935) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 936) := (Or.elim (step2074 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step83 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21266 (v : Nat → Prop) (input : SourceCNF v) : v 349 ∨ v 350 ∨ v 351 ∨ v 933 ∨ v 934 ∨ v 935 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 349) := fun z => denied (Or.inl z)
  have h1 : (¬ v 350) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 351) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 933) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 934) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 935) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 936) := (Or.elim (step21199 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step83 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21267 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 638) ∨ v 925 ∨ v 927 ∨ v 928 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 638 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 925) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 927) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 928) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 926 := (Or.elim (step82 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1552 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21268 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 670) ∨ v 925 ∨ v 927 ∨ v 928 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 670 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 925) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 927) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 928) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 926) := (Or.elim (step1620 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step82 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21269 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1158) ∨ v 925 ∨ v 927 ∨ v 928 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1158 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 925) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 927) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 928) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 926) := (Or.elim (step2048 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step82 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21270 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1738) ∨ v 925 ∨ v 927 ∨ v 928 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1738 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 925) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 927) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 928) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 926) := (Or.elim (step2052 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step82 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21271 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1970) ∨ v 925 ∨ v 927 ∨ v 928 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1970 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 925) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 927) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 928) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 926) := (Or.elim (step2056 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step82 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21272 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 189) ∨ v 1158 ∨ v 1159 ∨ v 1160 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 189 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1158) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1159) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1160) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1157) := (Or.elim (step415 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step98 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21273 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 797) ∨ v 1158 ∨ v 1159 ∨ v 1160 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 797 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1158) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1159) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1160) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1157) := (Or.elim (step1867 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step98 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21274 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 837) ∨ v 1158 ∨ v 1159 ∨ v 1160 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 837 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1158) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1159) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1160) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1157) := (Or.elim (step1927 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step98 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21275 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 925) ∨ v 1158 ∨ v 1159 ∨ v 1160 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 925 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1158) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1159) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1160) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1157) := (Or.elim (step2047 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step98 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21276 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1149) ∨ v 1158 ∨ v 1159 ∨ v 1160 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1149 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1158) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1159) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1160) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1157 := (Or.elim (step98 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2283 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21277 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 175) ∨ v 129 ∨ v 130 ∨ v 132 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 175 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 129) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 130) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 132) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 131) := (Or.elim (step177 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step2 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21278 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 219) ∨ v 129 ∨ v 130 ∨ v 132 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 219 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 129) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 130) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 132) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 131 := (Or.elim (step2 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step181 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21279 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 223) ∨ v 129 ∨ v 130 ∨ v 132 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 223 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 129) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 130) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 132) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 131) := (Or.elim (step185 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step2 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21280 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 259) ∨ v 129 ∨ v 130 ∨ v 132 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 259 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 129) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 130) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 132) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 131) := (Or.elim (step189 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step2 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
