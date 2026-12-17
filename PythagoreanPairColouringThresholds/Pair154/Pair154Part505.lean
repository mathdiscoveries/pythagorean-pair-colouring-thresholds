/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part504

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22041 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1257) ∨ v 754 ∨ v 755 ∨ v 756 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1257 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 754) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 755) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 756) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 753) := (Or.elim (step1771 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step67 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22042 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1357) ∨ v 754 ∨ v 755 ∨ v 756 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1357 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 754) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 755) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 756) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 753 := (Or.elim (step67 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1775 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step22043 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 417) ∨ v 1498 ∨ v 1499 ∨ v 1500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 417 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1498) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1499) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1497) := (Or.elim (step1083 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step121 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22044 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 525) ∨ v 1498 ∨ v 1499 ∨ v 1500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 525 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1498) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1499) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1497) := (Or.elim (step1319 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step121 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22045 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 797) ∨ v 1498 ∨ v 1499 ∨ v 1500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 797 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1498) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1499) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1497) := (Or.elim (step1871 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step121 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22046 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 897) ∨ v 1498 ∨ v 1499 ∨ v 1500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 897 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1498) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1499) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1497) := (Or.elim (step2023 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step121 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22047 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1197) ∨ v 1498 ∨ v 1499 ∨ v 1500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1197 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1498) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1499) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1497 := (Or.elim (step121 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2343 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step22048 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1401) ∨ v 1498 ∨ v 1499 ∨ v 1500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1401 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1498) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1499) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1497) := (Or.elim (step2507 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step121 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22049 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1437) ∨ v 1498 ∨ v 1499 ∨ v 1500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1437 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1498) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1499) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1497) := (Or.elim (step2551 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step121 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22050 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1697) ∨ v 1498 ∨ v 1499 ∨ v 1500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1697 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1498) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1499) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1497) := (Or.elim (step2595 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step121 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22051 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1997) ∨ v 1498 ∨ v 1499 ∨ v 1500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1997 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1498) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1499) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1497) := (Or.elim (step2599 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step121 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22052 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 144) ∨ v 189 ∨ v 190 ∨ v 191 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 144 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 190) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 192) := (Or.elim (step222 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step10 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22054 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 240) ∨ v 189 ∨ v 190 ∨ v 191 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 240 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 190) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 192) := (Or.elim (step386 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step10 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22055 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 256) ∨ v 189 ∨ v 190 ∨ v 191 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 256 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 190) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 192) := (Or.elim (step390 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step10 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22056 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 320) ∨ v 189 ∨ v 190 ∨ v 191 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 320 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 190) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 192) := (Or.elim (step394 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step10 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22057 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 360) ∨ v 189 ∨ v 190 ∨ v 191 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 360 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 190) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 192) := (Or.elim (step398 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step10 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22058 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 408) ∨ v 189 ∨ v 190 ∨ v 191 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 408 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 190) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 192) := (Or.elim (step402 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step10 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22059 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 560) ∨ v 189 ∨ v 190 ∨ v 191 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 560 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 190) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 192) := (Or.elim (step406 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step10 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22060 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 756) ∨ v 189 ∨ v 190 ∨ v 191 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 756 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 190) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 192) := (Or.elim (step410 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step10 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22061 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 780) ∨ v 189 ∨ v 190 ∨ v 191 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 780 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 190) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 192) := (Or.elim (step414 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step10 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22062 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1160) ∨ v 189 ∨ v 190 ∨ v 191 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1160 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 190) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 192) := (Or.elim (step418 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step10 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22063 (v : Nat → Prop) (input : SourceCNF v) : v 219 ∨ v 189 ∨ v 190 ∨ v 191 ∨ v 217 ∨ v 218 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 219) := fun z => denied (Or.inl z)
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 190) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 217) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 218) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 192) := (Or.elim (step21408 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step10 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22064 (v : Nat → Prop) (input : SourceCNF v) : v 206 ∨ v 189 ∨ v 190 ∨ v 191 ∨ v 205 ∨ v 207 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 206) := fun z => denied (Or.inl z)
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 190) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 205) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 207) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 192 := (Or.elim (step10 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step21606 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22065 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 239) ∨ v 621 ∨ v 622 ∨ v 624 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 239 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 621) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 623) := (Or.elim (step537 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step56 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
