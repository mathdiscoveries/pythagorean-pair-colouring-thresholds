/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part516

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22334 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1727) ∨ v 717 ∨ v 718 ∨ v 720 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1727 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 717) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 719) := (Or.elim (step1741 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step64 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22335 (v : Nat → Prop) (input : SourceCNF v) : v 130 ∨ v 129 ∨ v 132 ∨ v 717 ∨ v 718 ∨ v 720 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 130) := fun z => denied (Or.inl z)
  have h1 : (¬ v 129) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 132) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 717) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 719 := (Or.elim (step64 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21281 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step22336 (v : Nat → Prop) (input : SourceCNF v) : v 1870 ∨ v 717 ∨ v 718 ∨ v 720 ∨ v 1869 ∨ v 1872 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1870) := fun z => denied (Or.inl z)
  have h1 : (¬ v 717) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1869) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1872) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 719 := (Or.elim (step64 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21384 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22337 (v : Nat → Prop) (input : SourceCNF v) : v 816 ∨ v 717 ∨ v 718 ∨ v 720 ∨ v 813 ∨ v 814 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 816) := fun z => denied (Or.inl z)
  have h1 : (¬ v 717) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 813) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 814) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 719 := (Or.elim (step64 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21545 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step22338 (v : Nat → Prop) (input : SourceCNF v) : v 384 ∨ v 381 ∨ v 382 ∨ v 717 ∨ v 718 ∨ v 720 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 384) := fun z => denied (Or.inl z)
  have h1 : (¬ v 381) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 382) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 717) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 719) := (Or.elim (step21599 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step64 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22339 (v : Nat → Prop) (input : SourceCNF v) : v 1700 ∨ v 717 ∨ v 718 ∨ v 720 ∨ v 1697 ∨ v 1698 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1700) := fun z => denied (Or.inl z)
  have h1 : (¬ v 717) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1697) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 719) := (Or.elim (step21868 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step64 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22340 (v : Nat → Prop) (input : SourceCNF v) : v 300 ∨ v 297 ∨ v 298 ∨ v 717 ∨ v 718 ∨ v 720 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 300) := fun z => denied (Or.inl z)
  have h1 : (¬ v 297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 717) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 719 := (Or.elim (step64 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21943 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step22341 (v : Nat → Prop) (input : SourceCNF v) : v 430 ∨ v 429 ∨ v 432 ∨ v 717 ∨ v 718 ∨ v 720 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 430) := fun z => denied (Or.inl z)
  have h1 : (¬ v 429) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 432) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 717) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 719 := (Or.elim (step64 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21999 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step22342 (v : Nat → Prop) (input : SourceCNF v) : v 900 ∨ v 717 ∨ v 718 ∨ v 720 ∨ v 897 ∨ v 898 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 900) := fun z => denied (Or.inl z)
  have h1 : (¬ v 717) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 897) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 898) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 719 := (Or.elim (step64 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step22150 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step22343 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 218) ∨ v 1197 ∨ v 1199 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 218 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1198) := (Or.elim (step464 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22344 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 334) ∨ v 1197 ∨ v 1199 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 334 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1198) := (Or.elim (step828 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22345 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 498) ∨ v 1197 ∨ v 1199 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 498 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1198) := (Or.elim (step1244 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22346 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 638) ∨ v 1197 ∨ v 1199 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 638 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1198) := (Or.elim (step1556 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22347 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 718) ∨ v 1197 ∨ v 1199 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 718 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1198) := (Or.elim (step1728 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22348 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 898) ∨ v 1197 ∨ v 1199 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 898 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1198) := (Or.elim (step2020 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22349 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 958) ∨ v 1197 ∨ v 1199 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 958 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1198) := (Or.elim (step2096 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22350 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1150) ∨ v 1197 ∨ v 1199 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1150 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1198) := (Or.elim (step2288 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22351 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1218) ∨ v 1197 ∨ v 1199 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1218 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1198) := (Or.elim (step2328 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22352 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1298) ∨ v 1197 ∨ v 1199 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1298 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1198) := (Or.elim (step2336 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22353 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1358) ∨ v 1197 ∨ v 1199 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1358 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1198) := (Or.elim (step2340 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22354 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1498) ∨ v 1197 ∨ v 1199 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1498 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1198) := (Or.elim (step2344 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22355 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1738) ∨ v 1197 ∨ v 1199 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1738 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1198) := (Or.elim (step2352 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22356 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1818) ∨ v 1197 ∨ v 1199 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1818 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1198) := (Or.elim (step2356 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22357 (v : Nat → Prop) (input : SourceCNF v) : v 2000 ∨ v 1197 ∨ v 1199 ∨ v 1200 ∨ v 1997 ∨ v 1999 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 2000) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1997) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1999) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1198) := (Or.elim (step21659 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step100 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
