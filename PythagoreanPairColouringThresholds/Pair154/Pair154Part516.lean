/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part515

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22309 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 429) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 429 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step1095 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22310 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 517) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 517 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step1287 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22311 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 577) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 577 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step1403 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22312 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 621) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 621 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step1411 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22313 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 657) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 657 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step1415 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22314 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 717) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 717 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step1419 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22315 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 765) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 765 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step1423 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22316 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1077) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1077 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step1431 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22317 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1221) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1221 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step1435 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22318 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1229) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1229 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step1439 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22319 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1357) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1357 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step1443 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22320 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1677) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1677 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step1447 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22321 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1773) ∨ v 574 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1773 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 573) := (Or.elim (step1451 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22322 (v : Nat → Prop) (input : SourceCNF v) : v 598 ∨ v 574 ∨ v 575 ∨ v 576 ∨ v 599 ∨ v 600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 598) := fun z => denied (Or.inl z)
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 599) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 600) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 573) := (Or.elim (step21789 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22323 (v : Nat → Prop) (input : SourceCNF v) : v 960 ∨ v 574 ∨ v 575 ∨ v 576 ∨ v 958 ∨ v 959 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 960) := fun z => denied (Or.inl z)
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 575) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 576) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 958) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 573) := (Or.elim (step22204 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step52 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22324 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 447) ∨ v 717 ∨ v 718 ∨ v 720 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 447 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 717) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 719) := (Or.elim (step1129 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step64 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22325 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 539) ∨ v 717 ∨ v 718 ∨ v 720 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 539 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 717) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 719) := (Or.elim (step1337 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step64 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22326 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 575) ∨ v 717 ∨ v 718 ∨ v 720 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 575 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 717) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 719) := (Or.elim (step1421 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step64 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22327 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 755) ∨ v 717 ∨ v 718 ∨ v 720 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 755 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 717) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 719) := (Or.elim (step1701 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step64 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22328 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 779) ∨ v 717 ∨ v 718 ∨ v 720 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 779 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 717) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 719) := (Or.elim (step1705 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step64 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22329 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 959) ∨ v 717 ∨ v 718 ∨ v 720 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 959 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 717) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 719) := (Or.elim (step1717 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step64 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22331 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1091) ∨ v 717 ∨ v 718 ∨ v 720 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1091 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 717) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 719) := (Or.elim (step1725 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step64 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22332 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1199) ∨ v 717 ∨ v 718 ∨ v 720 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1199 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 717) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 719) := (Or.elim (step1729 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step64 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22333 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1539) ∨ v 717 ∨ v 718 ∨ v 720 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1539 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 717) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 719) := (Or.elim (step1733 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step64 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
