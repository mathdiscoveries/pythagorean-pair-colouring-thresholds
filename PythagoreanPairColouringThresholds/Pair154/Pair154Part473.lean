/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part472

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21227 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1979) ∨ v 1185 ∨ v 1186 ∨ v 1188 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1979 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1185) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1186) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1188) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1187) := (Or.elim (step2321 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step99 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21229 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 576) ∨ v 1077 ∨ v 1078 ∨ v 1079 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 576 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1077) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1078) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1079) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1080) := (Or.elim (step1434 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step92 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21230 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 672) ∨ v 1077 ∨ v 1078 ∨ v 1079 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 672 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1077) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1078) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1079) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1080) := (Or.elim (step1626 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step92 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21231 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 864) ∨ v 1077 ∨ v 1078 ∨ v 1079 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 864 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1077) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1078) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1079) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1080) := (Or.elim (step1954 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step92 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21232 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1224) ∨ v 1077 ∨ v 1078 ∨ v 1079 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1224 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1077) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1078) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1079) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1080) := (Or.elim (step2226 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step92 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21233 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1440) ∨ v 1077 ∨ v 1078 ∨ v 1079 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1440 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1077) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1078) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1079) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1080) := (Or.elim (step2230 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step92 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21234 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1800) ∨ v 1077 ∨ v 1078 ∨ v 1079 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1800 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1077) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1078) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1079) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1080 := (Or.elim (step92 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step2234 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21236 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 222) ∨ v 165 ∨ v 167 ∨ v 168 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 222 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 165) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 167) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 168) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 166) := (Or.elim (step296 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step7 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21237 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 278) ∨ v 165 ∨ v 167 ∨ v 168 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 278 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 165) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 167) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 168) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 166) := (Or.elim (step300 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step7 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21238 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 574) ∨ v 165 ∨ v 167 ∨ v 168 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 574 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 165) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 167) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 168) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 166) := (Or.elim (step304 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step7 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21239 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 598) ∨ v 165 ∨ v 167 ∨ v 168 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 598 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 165) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 167) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 168) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 166 := (Or.elim (step7 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step308 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21240 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1758) ∨ v 165 ∨ v 167 ∨ v 168 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1758 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 165) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 167) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 168) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 166) := (Or.elim (step312 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step7 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21241 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1766) ∨ v 165 ∨ v 167 ∨ v 168 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1766 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 165) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 167) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 168) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 166) := (Or.elim (step316 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step7 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21242 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 478) ∨ v 1765 ∨ v 1767 ∨ v 1768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 478 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1767) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1766) := (Or.elim (step1240 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step138 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21243 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 678) ∨ v 1765 ∨ v 1767 ∨ v 1768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 678 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1767) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1766) := (Or.elim (step1656 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step138 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21244 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 830) ∨ v 1765 ∨ v 1767 ∨ v 1768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 830 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1767) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1766) := (Or.elim (step1920 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step138 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21245 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1118) ∨ v 1765 ∨ v 1767 ∨ v 1768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1118 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1767) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1766) := (Or.elim (step2276 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step138 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21246 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1558) ∨ v 1765 ∨ v 1767 ∨ v 1768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1558 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1767) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1766) := (Or.elim (step2640 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step138 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21247 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1630) ∨ v 1765 ∨ v 1767 ∨ v 1768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1630 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1767) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1766) := (Or.elim (step2676 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step138 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21248 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1758) ∨ v 1765 ∨ v 1767 ∨ v 1768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1758 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1767) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1766) := (Or.elim (step2728 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step138 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21249 (v : Nat → Prop) (input : SourceCNF v) : v 168 ∨ v 165 ∨ v 167 ∨ v 1765 ∨ v 1767 ∨ v 1768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 168) := fun z => denied (Or.inl z)
  have h1 : (¬ v 165) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 167) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1765) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1767) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1768) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1766 := (Or.elim (step138 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21241 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step21250 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 359) ∨ v 1637 ∨ v 1638 ∨ v 1640 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 359 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1640) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1639) := (Or.elim (step913 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step130 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21251 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 671) ∨ v 1637 ∨ v 1638 ∨ v 1640 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 671 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1640) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1639 := (Or.elim (step130 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1641 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21254 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 278) ∨ v 997 ∨ v 999 ∨ v 1000 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 278 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 997) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 999) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1000) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 998 := (Or.elim (step85 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step636 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))
end Pair154Certificate
