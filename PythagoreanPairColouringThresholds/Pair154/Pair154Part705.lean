/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part704

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step27236 (v : Nat → Prop) (input : SourceCNF v) : v 1260 ∨ v 1197 ∨ v 1200 ∨ v 1257 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1260) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1197) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1257) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  exact (Or.elim (step27211 v input) (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step27250 (v : Nat → Prop) (input : SourceCNF v) : v 177 ∨ v 178 ∨ (¬ v 300) ∨ v 468 ∨ v 498 ∨ v 777 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 177) := fun z => denied (Or.inl z)
  have h1 : (¬ v 178) := fun z => denied (Or.inr (Or.inl z))
  have h2 : v 300 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inl z))))
  have h3 : (¬ v 468) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 498) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 777) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 180) := (Or.elim (step350 v input) (fun z => z) (fun tail => (False.elim (tail h2))))
  have u1 : (¬ v 500) := (Or.elim (step698 v input) (fun z => (False.elim (z h2))) (fun tail => tail))
  have u2 : (¬ v 780) := (Or.elim (step706 v input) (fun z => (False.elim (z h2))) (fun tail => tail))
  have u3 : (¬ v 467) := (Or.elim (step21844 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (u0 tail))))))))
  have u4 : v 497 := (Or.elim (step27139 v input) (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h4 tail))))))
  have u5 : (¬ v 466) := (Or.elim (step27155 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (u2 tail))))))
  exact (Or.elim (step21722 v input) (fun z => (False.elim (z u4))) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step27251 (v : Nat → Prop) (input : SourceCNF v) : v 1997 ∨ v 399 ∨ v 417 ∨ v 958 ∨ v 1040 ∨ v 1197 ∨ v 1678 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1997) := fun z => denied (Or.inl z)
  have h1 : (¬ v 399) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 417) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 958) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1197) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h6 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u2 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step11174 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (False.elim (h0 tail))))))))))))))))))

theorem step27252 (v : Nat → Prop) (input : SourceCNF v) : v 1997 ∨ v 417 ∨ v 958 ∨ (¬ v 959) ∨ v 1040 ∨ v 1678 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1997) := fun z => denied (Or.inl z)
  have h1 : (¬ v 417) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 958) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : v 959 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h4 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step11235 v input) (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))))))))

theorem step27253 (v : Nat → Prop) (input : SourceCNF v) : v 417 ∨ v 958 ∨ v 960 ∨ v 1040 ∨ (¬ v 1197) ∨ v 1678 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 417) := fun z => denied (Or.inl z)
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : v 1197 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h5 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1997) := (Or.elim (step2359 v input) (fun z => (False.elim (z h4))) (fun tail => tail))
  have u1 : v 959 := (Or.elim (step22212 v input) (fun z => (False.elim (z h4))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step27252 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z u1))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (h5 tail))))))))))))

theorem step27254 (v : Nat → Prop) (input : SourceCNF v) : v 399 ∨ v 397 ∨ (¬ v 420) ∨ v 577 ∨ v 959 ∨ v 1040 ∨ v 1278 ∨ v 1279 ∨ v 1342 ∨ v 1343 ∨ v 1505 ∨ v 1506 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 399) := fun z => denied (Or.inl z)
  have h1 : (¬ v 397) := fun z => denied (Or.inr (Or.inl z))
  have h2 : v 420 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inl z))))
  have h3 : (¬ v 577) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h6 : (¬ v 1278) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h7 : (¬ v 1279) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have h8 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have h9 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have h10 : (¬ v 1505) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have h11 : (¬ v 1506) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have u0 : (¬ v 400) := (Or.elim (step990 v input) (fun z => z) (fun tail => (False.elim (tail h2))))
  have u1 : (¬ v 580) := (Or.elim (step1062 v input) (fun z => (False.elim (z h2))) (fun tail => tail))
  have u2 : v 960 := (Or.elim (step27230 v input) (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h5 tail))))))))))
  have u3 : v 579 := (Or.elim (step22264 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u1 tail))))))))))))
  have u4 : v 1277 := (Or.elim (step21909 v input) (fun z => (False.elim (z u2))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (False.elim (h7 tail))))))))
  have u5 : v 1508 := (Or.elim (step21899 v input) (fun z => (False.elim (z u3))) (fun tail => (Or.elim tail (fun z => (False.elim (h10 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h11 z))) (fun tail => tail))))))
  have u6 : (¬ v 1341) := (Or.elim (step2431 v input) (fun z => (False.elim (z u4))) (fun tail => tail))
  exact (Or.elim (step22109 v input) (fun z => (False.elim (z u5))) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h8 z))) (fun tail => (False.elim (h9 tail))))))))

theorem step27256 (v : Nat → Prop) (input : SourceCNF v) : v 1257 ∨ (¬ v 755) ∨ v 1008 ∨ v 1040 ∨ v 1260 ∨ v 1997 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1257) := fun z => denied (Or.inl z)
  have h1 : v 755 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1997) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u2 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step14091 v input) (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))))))))))

theorem step27261 (v : Nat → Prop) (input : SourceCNF v) : v 756 ∨ v 237 ∨ v 238 ∨ v 240 ∨ v 621 ∨ v 622 ∨ v 720 ∨ v 754 ∨ v 780 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 756) := fun z => denied (Or.inl z)
  have h1 : (¬ v 237) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 238) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 240) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 621) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h6 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h7 : (¬ v 754) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have h8 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have h9 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have h10 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u2 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step13918 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h8 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h9 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h10 z))) (fun tail => (False.elim (u2 tail))))))))))))))))))))))))))

theorem step27263 (v : Nat → Prop) (input : SourceCNF v) : v 399 ∨ v 400 ∨ v 960 ∨ v 1006 ∨ v 1008 ∨ v 1040 ∨ v 1678 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 399) := fun z => denied (Or.inl z)
  have h1 : (¬ v 400) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1006) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1008) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h6 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u2 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step14667 v input) (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h6 tail))))))))))))))))))

theorem step27268 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1038) ∨ v 238 ∨ (¬ v 317) ∨ v 318 ∨ v 400 ∨ v 621 ∨ v 832 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1038 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 238) := fun z => denied (Or.inr (Or.inl z))
  have h2 : v 317 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 400) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 621) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h6 : (¬ v 832) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have u0 : (¬ v 237) := (Or.elim (step515 v input) (fun z => z) (fun tail => (False.elim (tail h2))))
  have u1 : (¬ v 397) := (Or.elim (step751 v input) (fun z => (False.elim (z h2))) (fun tail => tail))
  have u2 : (¬ v 829) := (Or.elim (step771 v input) (fun z => (False.elim (z h2))) (fun tail => tail))
  have u3 : (¬ v 622) := (Or.elim (step1520 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u4 : (¬ v 830) := (Or.elim (step1904 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u5 : v 399 := (Or.elim (step22261 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h4 tail))))))))
  have u6 : v 624 := (Or.elim (step22252 v input) (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u4 z))) (fun tail => (False.elim (h6 tail))))))))))))
  have u7 : v 240 := (Or.elim (step22378 v input) (fun z => (False.elim (z u5))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => tail))))))
  exact (Or.elim (step538 v input) (fun z => (False.elim (z u7))) (fun tail => (False.elim (tail u6))))

theorem step27277 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 717) ∨ v 189 ∨ v 191 ∨ v 755 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 717 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 755) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : (¬ v 777) := (Or.elim (step1703 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u1 : (¬ v 754) := (Or.elim (step27159 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h4 tail))))))
  have u2 : (¬ v 190) := (Or.elim (step27152 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h4 tail))))))
  have u3 : v 756 := (Or.elim (step22037 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step22060 v input) (fun z => (False.elim (z u3))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27278 (v : Nat → Prop) (input : SourceCNF v) : v 253 ∨ v 191 ∨ (¬ v 237) ∨ v 255 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 253) := fun z => denied (Or.inl z)
  have h1 : (¬ v 191) := fun z => denied (Or.inr (Or.inl z))
  have h2 : v 237 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inl z))))
  have h3 : (¬ v 255) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 189) := (Or.elim (step383 v input) (fun z => z) (fun tail => (False.elim (tail h2))))
  have u1 : (¬ v 317) := (Or.elim (step515 v input) (fun z => (False.elim (z h2))) (fun tail => tail))
  have u2 : (¬ v 190) := (Or.elim (step27225 v input) (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u1 tail))))))))
  have u3 : v 318 := (Or.elim (step27181 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => tail))))))))
  have u4 : (¬ v 256) := (Or.elim (step22055 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (False.elim (h1 tail))))))))
  exact (Or.elim (step22006 v input) (fun z => (False.elim (z u3))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u4 tail))))))))

theorem step27284 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1020) ∨ (¬ v 238) ∨ v 317 ∨ (¬ v 718) ∨ v 780 ∨ (¬ v 1005) ∨ v 1092 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1020 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : v 238 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 317) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : v 718 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h4 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : v 1005 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h6 : (¬ v 1092) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h7 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have u0 : (¬ v 190) := (Or.elim (step384 v input) (fun z => z) (fun tail => (False.elim (tail h1))))
  have u1 : (¬ v 318) := (Or.elim (step516 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  have u2 : (¬ v 898) := (Or.elim (step1712 v input) (fun z => (False.elim (z h3))) (fun tail => tail))
  have u3 : (¬ v 1090) := (Or.elim (step1724 v input) (fun z => (False.elim (z h3))) (fun tail => tail))
  have u4 : v 777 := (Or.elim (step27158 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (z h3))) (fun tail => (False.elim (h4 tail))))))
  have u5 : v 1197 := (Or.elim (step27199 v input) (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h7 tail))))))
  have u6 : (¬ v 253) := (Or.elim (step595 v input) (fun z => z) (fun tail => (False.elim (tail h5))))
  have u7 : v 1091 := (Or.elim (step22238 v input) (fun z => (False.elim (z h5))) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h6 tail))))))))
  have u8 : (¬ v 256) := (Or.elim (step27171 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u1 tail))))))
  have u9 : (¬ v 189) := (Or.elim (step411 v input) (fun z => z) (fun tail => (False.elim (tail u4))))
  have u10 : (¬ v 897) := (Or.elim (step2019 v input) (fun z => z) (fun tail => (False.elim (tail u5))))
  have u11 : (¬ v 543) := (Or.elim (step1365 v input) (fun z => z) (fun tail => (False.elim (tail u7))))
  have u12 : v 191 := (Or.elim (step27181 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u9 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u1 tail))))))))))
  have u13 : (¬ v 255) := (Or.elim (step389 v input) (fun z => (False.elim (z u12))) (fun tail => tail))
  have u14 : (¬ v 478) := (Or.elim (step22007 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (False.elim (u8 tail))))))))
  have u15 : (¬ v 542) := (Or.elim (step22008 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (False.elim (u8 tail))))))))
  exact (Or.elim (step17618 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (u14 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u15 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (False.elim (u2 tail))))))))))))

theorem step27285 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 237) ∨ v 260 ∨ v 958 ∨ v 959 ∨ v 1040 ∨ v 1358 ∨ v 1360 ∨ (¬ v 1678) ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 237 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 260) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 958) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h6 : (¬ v 1360) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h7 : v 1678 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have h8 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have u0 : (¬ v 258) := (Or.elim (step620 v input) (fun z => z) (fun tail => (False.elim (tail h7))))
  have u1 : (¬ v 574) := (Or.elim (step1448 v input) (fun z => z) (fun tail => (False.elim (tail h7))))
  have u2 : (¬ v 1698) := (Or.elim (step2688 v input) (fun z => (False.elim (z h7))) (fun tail => tail))
  have u3 : (¬ v 257) := (Or.elim (step507 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u4 : (¬ v 621) := (Or.elim (step535 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u5 : v 1697 := (Or.elim (step21994 v input) (fun z => (False.elim (h8 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u2 tail))))))))))))
  have u6 : (¬ v 1357) := (Or.elim (step2487 v input) (fun z => z) (fun tail => (False.elim (tail u5))))
  have u7 : (¬ v 575) := (Or.elim (step22189 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h6 tail))))))))
  have u8 : v 576 := (Or.elim (step22308 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u7 z))) (fun tail => tail))))))
  have u9 : (¬ v 624) := (Or.elim (step1414 v input) (fun z => (False.elim (z u8))) (fun tail => tail))
  have u10 : (¬ v 960) := (Or.elim (step1430 v input) (fun z => (False.elim (z u8))) (fun tail => tail))
  have u11 : v 622 := (Or.elim (step22078 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u9 tail))))))))))))
  have u12 : v 1038 := (Or.elim (step27193 v input) (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => tail))))))))
  exact (Or.elim (step1520 v input) (fun z => (False.elim (z u11))) (fun tail => (False.elim (tail u12))))

theorem step27289 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1678) ∨ v 720 ∨ (¬ v 1008) ∨ v 1090 ∨ v 1091 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1678 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 720) := fun z => denied (Or.inr (Or.inl z))
  have h2 : v 1008 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inl z))))
  have h3 : (¬ v 1090) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1091) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step20964 v input) (fun z => (False.elim (z h2))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (tail h0))))))))))))

theorem step27309 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 237) ∨ v 574 ∨ v 717 ∨ (¬ v 1005) ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 237 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 574) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 717) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : v 1005 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h4 : (¬ v 1197) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22624 v input) (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (u1 tail))))))))))))))

theorem step27346 (v : Nat → Prop) (input : SourceCNF v) : v 1040 ∨ v 237 ∨ v 238 ∨ v 318 ∨ v 959 ∨ (¬ v 1008) ∨ v 1038 ∨ (¬ v 1678) := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1040) := fun z => denied (Or.inl z)
  have h1 : (¬ v 237) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 238) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 318) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : v 1008 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h6 : (¬ v 1038) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h7 : v 1678 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have u0 : (¬ v 960) := (Or.elim (step2082 v input) (fun z => z) (fun tail => (False.elim (tail h5))))
  have u1 : (¬ v 1260) := (Or.elim (step2146 v input) (fun z => (False.elim (z h5))) (fun tail => tail))
  have u2 : (¬ v 397) := (Or.elim (step27183 v input) (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h0 tail))))))
  have u3 : v 958 := (Or.elim (step27193 v input) (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h6 tail))))))))))
  have u4 : v 1257 := (Or.elim (step27150 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (tail h7))))))
  have u5 : (¬ v 317) := (Or.elim (step775 v input) (fun z => z) (fun tail => (False.elim (tail u4))))
  have u6 : (¬ v 400) := (Or.elim (step27173 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (False.elim (h3 tail))))))
  have u7 : (¬ v 240) := (Or.elim (step27170 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (False.elim (h3 tail))))))
  have u8 : v 399 := (Or.elim (step22260 v input) (fun z => (False.elim (z u3))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u6 tail))))))))
  exact (Or.elim (step22378 v input) (fun z => (False.elim (z u8))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u7 tail))))))))

theorem step27354 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 190) ∨ v 755 ∨ v 756 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 190 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 755) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 756) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 754) := (Or.elim (step408 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u1 : v 777 := (Or.elim (step27152 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (z h0))) (fun tail => (False.elim (h3 tail))))))
  exact (Or.elim (step22038 v input) (fun z => (False.elim (z u1))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27375 (v : Nat → Prop) (input : SourceCNF v) : v 1038 ∨ v 189 ∨ v 191 ∨ v 237 ∨ v 238 ∨ (¬ v 336) ∨ (¬ v 417) ∨ v 700 ∨ v 1040 ∨ v 1151 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1038) := fun z => denied (Or.inl z)
  have h1 : (¬ v 189) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 191) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 237) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 238) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : v 336 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h6 : v 417 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have h7 : (¬ v 700) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have h8 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have h9 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have u0 : (¬ v 560) := (Or.elim (step814 v input) (fun z => (False.elim (z h5))) (fun tail => tail))
  have u1 : (¬ v 1152) := (Or.elim (step826 v input) (fun z => (False.elim (z h5))) (fun tail => tail))
  have u2 : v 1150 := (Or.elim (step27192 v input) (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h8 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h9 z))) (fun tail => (False.elim (u1 tail))))))))))
  have u3 : (¬ v 698) := (Or.elim (step1664 v input) (fun z => z) (fun tail => (False.elim (tail u2))))
  have u4 : v 699 := (Or.elim (step22080 v input) (fun z => (False.elim (z h6))) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h7 tail))))))))
  have u5 : (¬ v 559) := (Or.elim (step1373 v input) (fun z => z) (fun tail => (False.elim (tail u4))))
  have u6 : v 240 := (Or.elim (step22380 v input) (fun z => (False.elim (z u4))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => tail))))))
  have u7 : v 558 := (Or.elim (step21968 v input) (fun z => (False.elim (z h6))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (False.elim (u0 tail))))))))
  have u8 : v 190 := (Or.elim (step22054 v input) (fun z => (False.elim (z u6))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step404 v input) (fun z => (False.elim (z u8))) (fun tail => (False.elim (tail u7))))

theorem step27396 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 718) ∨ v 959 ∨ v 960 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 718 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 959) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 958) := (Or.elim (step1716 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u1 : v 1197 := (Or.elim (step27199 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))
  exact (Or.elim (step22212 v input) (fun z => (False.elim (z u1))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27399 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 830) ∨ v 317 ∨ (¬ v 575) ∨ v 765 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 830 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : v 575 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inl z))))
  have h3 : (¬ v 765) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 318) := (Or.elim (step772 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u1 : (¬ v 766) := (Or.elim (step1784 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u2 : v 768 := (Or.elim (step22139 v input) (fun z => (False.elim (z h2))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => tail))))))
  exact (Or.elim (step27176 v input) (fun z => (False.elim (z u2))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (u0 tail))))))

theorem step27436 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1091) ∨ v 408 ∨ v 542 ∨ v 544 ∨ v 669 ∨ v 671 ∨ v 678 ∨ v 894 ∨ v 895 ∨ v 1120 ∨ v 1218 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1091 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 408) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 542) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 544) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 669) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h6 : (¬ v 678) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h7 : (¬ v 894) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have h8 : (¬ v 895) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have h9 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have h10 : (¬ v 1218) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have u0 : (¬ v 543) := (Or.elim (step1365 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u1 : (¬ v 677) := (Or.elim (step21305 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
  have u2 : (¬ v 405) := (Or.elim (step21303 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
  have u3 : (¬ v 1217) := (Or.elim (step21308 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
  have u4 : v 1220 := (Or.elim (step21415 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h10 z))) (fun tail => tail))))))
  have u5 : v 893 := (Or.elim (step21564 v input) (fun z => (False.elim (z u4))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (False.elim (h8 tail))))))))
  have u6 : v 1118 := (Or.elim (step27121 v input) (fun z => (False.elim (z u5))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h9 tail))))))
  have u7 : (¬ v 406) := (Or.elim (step1024 v input) (fun z => z) (fun tail => (False.elim (tail u6))))
  have u8 : (¬ v 670) := (Or.elim (step1628 v input) (fun z => z) (fun tail => (False.elim (tail u6))))
  have u9 : (¬ v 679) := (Or.elim (step21469 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u7 z))) (fun tail => (False.elim (h1 tail))))))))
  exact (Or.elim (step21706 v input) (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u8 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (False.elim (u9 tail))))))))))))

theorem step27490 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1008) ∨ (¬ v 417) ∨ v 718 ∨ v 720 ∨ v 958 ∨ v 959 ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1008 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : v 417 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 718) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 958) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h6 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have u0 : (¬ v 960) := (Or.elim (step2082 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u1 : (¬ v 1092) := (Or.elim (step2138 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u2 : v 1038 := (Or.elim (step27193 v input) (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => tail))))))))
  have u3 : (¬ v 717) := (Or.elim (step22205 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (u0 tail))))))))
  have u4 : (¬ v 1090) := (Or.elim (step2172 v input) (fun z => (False.elim (z u2))) (fun tail => tail))
  have u5 : (¬ v 1091) := (Or.elim (step22331 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step22236 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (u4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (False.elim (u1 tail))))))))

theorem step27494 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 189) ∨ v 755 ∨ v 756 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 189 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 755) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 756) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 777) := (Or.elim (step411 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u1 : v 754 := (Or.elim (step22036 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step27159 v input) (fun z => (False.elim (z u1))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))
end Pair154Certificate
