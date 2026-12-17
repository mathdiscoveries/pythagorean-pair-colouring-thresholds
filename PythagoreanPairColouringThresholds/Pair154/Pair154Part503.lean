/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part502

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21991 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1679) ∨ v 257 ∨ v 258 ∨ v 260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1679 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 258) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 259) := (Or.elim (step621 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step19 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21992 (v : Nat → Prop) (input : SourceCNF v) : v 130 ∨ v 129 ∨ v 132 ∨ v 257 ∨ v 258 ∨ v 260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 130) := fun z => denied (Or.inl z)
  have h1 : (¬ v 129) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 132) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 257) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 258) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 260) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 259 := (Or.elim (step19 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21280 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step21993 (v : Nat → Prop) (input : SourceCNF v) : v 288 ∨ v 257 ∨ v 258 ∨ v 260 ∨ v 285 ∨ v 286 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 288) := fun z => denied (Or.inl z)
  have h1 : (¬ v 257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 258) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 260) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 285) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 286) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 259) := (Or.elim (step21628 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step19 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21994 (v : Nat → Prop) (input : SourceCNF v) : v 1700 ∨ v 257 ∨ v 258 ∨ v 260 ∨ v 1697 ∨ v 1698 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1700) := fun z => denied (Or.inl z)
  have h1 : (¬ v 257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 258) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 260) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1697) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 259) := (Or.elim (step21864 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step19 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21995 (v : Nat → Prop) (input : SourceCNF v) : v 250 ∨ v 249 ∨ v 252 ∨ v 257 ∨ v 258 ∨ v 260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 250) := fun z => denied (Or.inl z)
  have h1 : (¬ v 249) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 252) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 257) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 258) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 260) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 259 := (Or.elim (step19 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21932 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step21996 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 467) ∨ v 429 ∨ v 430 ∨ v 432 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 467 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 429) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 430) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 432) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 431) := (Or.elim (step1089 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step38 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21997 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 539) ∨ v 429 ∨ v 430 ∨ v 432 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 539 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 429) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 430) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 432) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 431) := (Or.elim (step1093 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step38 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21998 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 575) ∨ v 429 ∨ v 430 ∨ v 432 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 575 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 429) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 430) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 432) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 431) := (Or.elim (step1097 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step38 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21999 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 719) ∨ v 429 ∨ v 430 ∨ v 432 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 719 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 429) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 430) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 432) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 431) := (Or.elim (step1101 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step38 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22000 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 923) ∨ v 429 ∨ v 430 ∨ v 432 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 923 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 429) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 430) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 432) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 431) := (Or.elim (step1105 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step38 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22001 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1019) ∨ v 429 ∨ v 430 ∨ v 432 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1019 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 429) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 430) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 432) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 431) := (Or.elim (step1109 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step38 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22002 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1259) ∨ v 429 ∨ v 430 ∨ v 432 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1259 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 429) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 430) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 432) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 431) := (Or.elim (step1113 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step38 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22003 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1919) ∨ v 429 ∨ v 430 ∨ v 432 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1919 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 429) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 430) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 432) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 431) := (Or.elim (step1117 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step38 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22004 (v : Nat → Prop) (input : SourceCNF v) : v 178 ∨ v 177 ∨ v 180 ∨ v 429 ∨ v 430 ∨ v 432 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 178) := fun z => denied (Or.inl z)
  have h1 : (¬ v 177) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 180) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 429) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 430) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 432) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 431 := (Or.elim (step38 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21843 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step22005 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 190) ∨ v 253 ∨ v 255 ∨ v 256 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 190 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 253) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 255) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 256) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 254) := (Or.elim (step388 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step18 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22006 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 318) ∨ v 253 ∨ v 255 ∨ v 256 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 318 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 253) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 255) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 256) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 254 := (Or.elim (step18 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step584 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step22007 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 478) ∨ v 253 ∨ v 255 ∨ v 256 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 478 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 253) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 255) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 256) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 254) := (Or.elim (step588 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step18 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22008 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 542) ∨ v 253 ∨ v 255 ∨ v 256 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 542 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 253) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 255) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 256) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 254) := (Or.elim (step592 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step18 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22009 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1006) ∨ v 253 ∨ v 255 ∨ v 256 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1006 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 253) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 255) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 256) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 254) := (Or.elim (step596 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step18 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22010 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1038) ∨ v 253 ∨ v 255 ∨ v 256 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1038 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 253) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 255) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 256) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 254) := (Or.elim (step600 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step18 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22011 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2038) ∨ v 253 ∨ v 255 ∨ v 256 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2038 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 253) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 255) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 256) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 254) := (Or.elim (step604 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step18 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22012 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 180) ∨ v 797 ∨ v 798 ∨ v 799 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 180 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 797) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 798) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 799) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 800) := (Or.elim (step362 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step71 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22013 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 224) ∨ v 797 ∨ v 798 ∨ v 799 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 224 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 797) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 798) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 799) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 800) := (Or.elim (step498 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step71 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22014 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 600) ∨ v 797 ∨ v 798 ∨ v 799 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 600 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 797) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 798) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 799) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 800) := (Or.elim (step1474 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step71 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))
end Pair154Certificate
