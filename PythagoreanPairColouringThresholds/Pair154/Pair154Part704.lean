/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part703

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step27197 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 498) ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 498 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22345 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27198 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 638) ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 638 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22346 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27199 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 718) ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 718 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22347 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27200 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 898) ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 898 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22348 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27201 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 958) ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 958 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22349 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27202 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1150) ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1150 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22350 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27203 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1218) ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1218 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22351 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27205 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1358) ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1358 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22353 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27206 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1498) ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1498 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22354 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27207 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1738) ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1738 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22355 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27208 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1818) ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1818 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22356 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27209 (v : Nat → Prop) (input : SourceCNF v) : v 1997 ∨ v 1197 ∨ v 1200 ∨ v 1999 ∨ v 2000 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1997) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1999) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 2000) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22357 v input) (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h3 tail))))))))))))

theorem step27210 (v : Nat → Prop) (input : SourceCNF v) : v 1599 ∨ v 1197 ∨ v 1200 ∨ v 1597 ∨ v 1600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1599) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1597) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1600) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22358 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h4 tail))))))))))))

theorem step27211 (v : Nat → Prop) (input : SourceCNF v) : v 1260 ∨ v 1197 ∨ v 1200 ∨ v 1257 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1260) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1257) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1299 := (step26661 v input)
  exact (Or.elim (step8044 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (h0 tail))))))))))

theorem step27221 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 621) ∨ v 780 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 621 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 780) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr z))
  have u0 : (¬ v 777) := (Or.elim (step1507 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u1 : v 1038 := (Or.elim (step27185 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h2 tail))))))
  exact (Or.elim (step27161 v input) (fun z => (False.elim (z u1))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h1 tail))))))

theorem step27222 (v : Nat → Prop) (input : SourceCNF v) : v 417 ∨ v 420 ∨ (¬ v 1006) ∨ v 1040 ∨ v 1092 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 417) := fun z => denied (Or.inl z)
  have h1 : (¬ v 420) := fun z => denied (Or.inr (Or.inl z))
  have h2 : v 1006 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inl z))))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1092) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : (¬ v 1038) := (Or.elim (step2132 v input) (fun z => (False.elim (z h2))) (fun tail => tail))
  have u1 : (¬ v 1090) := (Or.elim (step2136 v input) (fun z => (False.elim (z h2))) (fun tail => tail))
  have u2 : v 419 := (Or.elim (step22287 v input) (fun z => (False.elim (z h2))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h1 tail))))))))
  have u3 : v 1091 := (Or.elim (step27194 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h4 tail))))))))))
  exact (Or.elim (step1077 v input) (fun z => (False.elim (z u2))) (fun tail => (False.elim (tail u3))))

theorem step27225 (v : Nat → Prop) (input : SourceCNF v) : v 253 ∨ (¬ v 190) ∨ v 255 ∨ v 317 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 253) := fun z => denied (Or.inl z)
  have h1 : v 190 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 255) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 317) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 318) := (Or.elim (step392 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  have u1 : v 256 := (Or.elim (step22005 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => tail))))))
  exact (Or.elim (step27171 v input) (fun z => (False.elim (z u1))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))

theorem step27226 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 622) ∨ v 780 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 622 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 780) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr z))
  have u0 : (¬ v 1038) := (Or.elim (step1520 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u1 : v 777 := (Or.elim (step27156 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h1 tail))))))
  exact (Or.elim (step27186 v input) (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z u1))) (fun tail => (False.elim (u0 tail))))))

theorem step27228 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 400) ∨ v 417 ∨ (¬ v 720) ∨ (¬ v 958) ∨ v 1008 ∨ (¬ v 1678) := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 400 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : v 720 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inl z))))
  have h3 : v 958 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h4 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : v 1678 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have u0 : (¬ v 420) := (Or.elim (step990 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u1 : (¬ v 1040) := (Or.elim (step1006 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u2 : (¬ v 1092) := (Or.elim (step1726 v input) (fun z => (False.elim (z h2))) (fun tail => tail))
  have u3 : (¬ v 1006) := (Or.elim (step2156 v input) (fun z => z) (fun tail => (False.elim (tail h5))))
  have u4 : (¬ v 1038) := (Or.elim (step2084 v input) (fun z => (False.elim (z h3))) (fun tail => tail))
  have u5 : (¬ v 1005) := (Or.elim (step27189 v input) (fun z => (False.elim (u4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u1 tail))))))
  have u6 : (¬ v 419) := (Or.elim (step22362 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (False.elim (h4 tail))))))))
  have u7 : (¬ v 1091) := (Or.elim (step22366 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (False.elim (h4 tail))))))))
  have u8 : (¬ v 1090) := (Or.elim (step22288 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (False.elim (u0 tail))))))))
  exact (Or.elim (step27194 v input) (fun z => (False.elim (u4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u8 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u7 z))) (fun tail => (False.elim (u2 tail))))))))))

theorem step27229 (v : Nat → Prop) (input : SourceCNF v) : v 830 ∨ v 317 ∨ v 318 ∨ v 765 ∨ (¬ v 958) ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 830) := fun z => denied (Or.inl z)
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 765) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : v 958 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h5 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 766) := (Or.elim (step1792 v input) (fun z => z) (fun tail => (False.elim (tail h4))))
  have u1 : (¬ v 1038) := (Or.elim (step2084 v input) (fun z => (False.elim (z h4))) (fun tail => tail))
  have u2 : (¬ v 832) := (Or.elim (step27177 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))
  have u3 : (¬ v 768) := (Or.elim (step27176 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))
  have u4 : (¬ v 829) := (Or.elim (step27187 v input) (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h5 tail))))))
  exact (Or.elim (step22253 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (u2 tail))))))))))))

theorem step27230 (v : Nat → Prop) (input : SourceCNF v) : v 399 ∨ v 400 ∨ v 959 ∨ v 960 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 399) := fun z => denied (Or.inl z)
  have h1 : (¬ v 400) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step6327 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h4 tail))))))))))))

theorem step27232 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 419) ∨ (¬ v 240) ∨ v 622 ∨ (¬ v 718) ∨ (¬ v 1038) := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 419 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : v 240 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : v 718 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h4 : v 1038 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 399) := (Or.elim (step989 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u1 : (¬ v 144) := (Or.elim (step226 v input) (fun z => z) (fun tail => (False.elim (tail h1))))
  have u2 : (¬ v 180) := (Or.elim (step346 v input) (fun z => z) (fun tail => (False.elim (tail h1))))
  have u3 : (¬ v 300) := (Or.elim (step514 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  have u4 : (¬ v 624) := (Or.elim (step538 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  have u5 : (¬ v 400) := (Or.elim (step530 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  have u6 : (¬ v 576) := (Or.elim (step534 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  have u7 : (¬ v 958) := (Or.elim (step2084 v input) (fun z => z) (fun tail => (False.elim (tail h4))))
  have u8 : (¬ v 1006) := (Or.elim (step2132 v input) (fun z => z) (fun tail => (False.elim (tail h4))))
  have u9 : v 397 := (Or.elim (step22261 v input) (fun z => (False.elim (z h4))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (u5 tail))))))))
  have u10 : (¬ v 298) := (Or.elim (step700 v input) (fun z => z) (fun tail => (False.elim (tail h3))))
  have u11 : (¬ v 430) := (Or.elim (step1100 v input) (fun z => z) (fun tail => (False.elim (tail h3))))
  have u12 : (¬ v 574) := (Or.elim (step1420 v input) (fun z => z) (fun tail => (False.elim (tail h3))))
  have u13 : (¬ v 754) := (Or.elim (step1700 v input) (fun z => (False.elim (z h3))) (fun tail => tail))
  have u14 : v 621 := (Or.elim (step22066 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u4 tail))))))))
  have u15 : (¬ v 297) := (Or.elim (step691 v input) (fun z => z) (fun tail => (False.elim (tail u9))))
  have u16 : (¬ v 317) := (Or.elim (step751 v input) (fun z => z) (fun tail => (False.elim (tail u9))))
  have u17 : (¬ v 777) := (Or.elim (step1507 v input) (fun z => (False.elim (z u14))) (fun tail => tail))
  have u18 : v 575 := (Or.elim (step22312 v input) (fun z => (False.elim (z u14))) (fun tail => (Or.elim tail (fun z => (False.elim (u12 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u6 tail))))))))
  have u19 : v 318 := (Or.elim (step27170 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (u16 z))) (fun tail => tail))))
  have u20 : v 780 := (Or.elim (step27161 v input) (fun z => (False.elim (z h4))) (fun tail => (Or.elim tail (fun z => (False.elim (u17 z))) (fun tail => tail))))
  have u21 : (¬ v 959) := (Or.elim (step1429 v input) (fun z => (False.elim (z u18))) (fun tail => tail))
  have u22 : (¬ v 190) := (Or.elim (step392 v input) (fun z => z) (fun tail => (False.elim (tail u19))))
  have u23 : (¬ v 756) := (Or.elim (step1762 v input) (fun z => z) (fun tail => (False.elim (tail u20))))
  have u24 : v 960 := (Or.elim (step22203 v input) (fun z => (False.elim (z u9))) (fun tail => (Or.elim tail (fun z => (False.elim (u7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u21 z))) (fun tail => tail))))))
  have u25 : (¬ v 1008) := (Or.elim (step2082 v input) (fun z => (False.elim (z u24))) (fun tail => tail))
  have u26 : v 1005 := (Or.elim (step22362 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u8 z))) (fun tail => (False.elim (u25 tail))))))))
  have u27 : (¬ v 1257) := (Or.elim (step2143 v input) (fun z => (False.elim (z u26))) (fun tail => tail))
  have u28 : v 755 := (Or.elim (step22039 v input) (fun z => (False.elim (z u26))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u23 tail))))))))
  have u29 : v 1260 := (Or.elim (step27142 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (z u19))) (fun tail => (False.elim (u27 tail))))))
  have u30 : (¬ v 191) := (Or.elim (step409 v input) (fun z => z) (fun tail => (False.elim (tail u28))))
  have u31 : (¬ v 432) := (Or.elim (step1114 v input) (fun z => z) (fun tail => (False.elim (tail u29))))
  have u32 : v 189 := (Or.elim (step22054 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u22 z))) (fun tail => (False.elim (u30 tail))))))))
  have u33 : v 429 := (Or.elim (step21998 v input) (fun z => (False.elim (z u18))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (False.elim (u31 tail))))))))
  have u34 : (¬ v 141) := (Or.elim (step219 v input) (fun z => z) (fun tail => (False.elim (tail u32))))
  have u35 : (¬ v 177) := (Or.elim (step351 v input) (fun z => z) (fun tail => (False.elim (tail u33))))
  have u36 : v 142 := (Or.elim (step27141 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u34 z))) (fun tail => (False.elim (u1 tail))))))
  have u37 : v 178 := (Or.elim (step21948 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u35 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u15 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (False.elim (u3 tail))))))))))))
  exact (Or.elim (step216 v input) (fun z => (False.elim (z u36))) (fun tail => (False.elim (tail u37))))

theorem step27233 (v : Nat → Prop) (input : SourceCNF v) : v 1600 ∨ (¬ v 959) ∨ v 1005 ∨ (¬ v 1197) ∨ v 1677 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1600) := fun z => denied (Or.inl z)
  have h1 : v 959 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1005) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : v 1197 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h4 : (¬ v 1677) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1259) := (Or.elim (step2409 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step7057 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))))))))

theorem step27234 (v : Nat → Prop) (input : SourceCNF v) : v 657 ∨ v 395 ∨ v 396 ∨ (¬ v 669) ∨ v 1118 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 657) := fun z => denied (Or.inl z)
  have h1 : (¬ v 395) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 396) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : v 669 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h4 : (¬ v 1118) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  exact (Or.elim (step7058 v input) (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (tail u0))))))))))))
end Pair154Certificate
