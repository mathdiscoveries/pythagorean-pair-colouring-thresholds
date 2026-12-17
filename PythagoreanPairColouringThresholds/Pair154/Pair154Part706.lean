/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part705

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step27540 (v : Nat → Prop) (input : SourceCNF v) : v 399 ∨ (¬ v 238) ∨ v 317 ∨ v 397 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 399) := fun z => denied (Or.inl z)
  have h1 : v 238 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 317) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 397) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 318) := (Or.elim (step516 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  have u1 : v 400 := (Or.elim (step22254 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => tail))))))
  exact (Or.elim (step27173 v input) (fun z => (False.elim (z u1))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u0 tail))))))

theorem step27541 (v : Nat → Prop) (input : SourceCNF v) : v 399 ∨ (¬ v 240) ∨ v 317 ∨ v 397 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 399) := fun z => denied (Or.inl z)
  have h1 : v 240 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 317) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 397) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 400) := (Or.elim (step530 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  have u1 : v 318 := (Or.elim (step27170 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => tail))))
  exact (Or.elim (step22256 v input) (fun z => (False.elim (z u1))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step27563 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 240) ∨ v 142 ∨ (¬ v 417) := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 240 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 142) := fun z => denied (Or.inr (Or.inl z))
  have h2 : v 417 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr z)))
  have u0 : (¬ v 144) := (Or.elim (step226 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u1 : (¬ v 141) := (Or.elim (step235 v input) (fun z => z) (fun tail => (False.elim (tail h2))))
  exact (Or.elim (step27141 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (u0 tail))))))

theorem step27564 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 766) ∨ (¬ v 417) ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 766 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : v 417 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr z))
  have u0 : (¬ v 1438) := (Or.elim (step1800 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u1 : (¬ v 1437) := (Or.elim (step1079 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  exact (Or.elim (step27140 v input) (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (u0 tail))))))

theorem step27565 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2028) ∨ (¬ v 417) ∨ v 1438 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2028 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : v 417 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr z))
  have u0 : (¬ v 1440) := (Or.elim (step2586 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u1 : (¬ v 1437) := (Or.elim (step1079 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  exact (Or.elim (step27140 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))

theorem step27568 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 832) ∨ (¬ v 777) ∨ v 1038 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 832 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : v 777 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1038) := fun z => denied (Or.inr (Or.inr z))
  have u0 : (¬ v 1040) := (Or.elim (step1906 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step27186 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h1))) (fun tail => (False.elim (h2 tail))))))

theorem step27576 (v : Nat → Prop) (input : SourceCNF v) : v 1087 ∨ v 814 ∨ v 897 ∨ v 900 ∨ v 1017 ∨ v 1018 ∨ v 1020 ∨ v 1357 ∨ v 1358 ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1087) := fun z => denied (Or.inl z)
  have h1 : (¬ v 814) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 897) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 900) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1017) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1018) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h6 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h7 : (¬ v 1357) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have h8 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have h9 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have u0 : v 816 := (Or.elim (step25460 v input) (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h8 z))) (fun tail => (False.elim (h9 tail))))))))))))))))))))))
  have u1 : v 1360 := (Or.elim (step22200 v input) (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h8 z))) (fun tail => tail))))))))))
  exact (Or.elim (step1902 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail u1))))

theorem step27579 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1357) ∨ v 814 ∨ v 816 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1357 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 814) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 816) := fun z => denied (Or.inr (Or.inr z))
  have u0 : (¬ v 813) := (Or.elim (step1899 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step27105 v input) (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h1 tail))))))

theorem step27583 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 397) ∨ v 498 ∨ v 500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 397 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 498) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 500) := fun z => denied (Or.inr (Or.inr z))
  have u0 : (¬ v 497) := (Or.elim (step991 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step27139 v input) (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h1 tail))))))

theorem step27587 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1005) ∨ (¬ v 622) ∨ v 1040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1005 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : v 622 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1040) := fun z => denied (Or.inr (Or.inr z))
  have u0 : (¬ v 1038) := (Or.elim (step1520 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  exact (Or.elim (step27189 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h0))) (fun tail => (False.elim (h2 tail))))))

theorem step27590 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 720) ∨ (¬ v 237) ∨ v 898 ∨ (¬ v 1017) ∨ (¬ v 1678) := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 720 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : v 237 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 898) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : v 1017 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h4 : v 1678 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 257) := (Or.elim (step507 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  have u1 : (¬ v 317) := (Or.elim (step515 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  have u2 : (¬ v 621) := (Or.elim (step535 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  have u3 : (¬ v 153) := (Or.elim (step263 v input) (fun z => z) (fun tail => (False.elim (tail h3))))
  have u4 : (¬ v 1697) := (Or.elim (step2167 v input) (fun z => (False.elim (z h3))) (fun tail => tail))
  have u5 : (¬ v 813) := (Or.elim (step1887 v input) (fun z => z) (fun tail => (False.elim (tail h3))))
  have u6 : (¬ v 1005) := (Or.elim (step2127 v input) (fun z => z) (fun tail => (False.elim (tail h3))))
  have u7 : (¬ v 1357) := (Or.elim (step2159 v input) (fun z => (False.elim (z h3))) (fun tail => tail))
  have u8 : (¬ v 258) := (Or.elim (step620 v input) (fun z => z) (fun tail => (False.elim (tail h4))))
  have u9 : (¬ v 574) := (Or.elim (step1448 v input) (fun z => z) (fun tail => (False.elim (tail h4))))
  have u10 : (¬ v 1006) := (Or.elim (step2156 v input) (fun z => z) (fun tail => (False.elim (tail h4))))
  have u11 : (¬ v 1698) := (Or.elim (step2688 v input) (fun z => (False.elim (z h4))) (fun tail => tail))
  have u12 : (¬ v 1700) := (Or.elim (step1738 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u13 : (¬ v 576) := (Or.elim (step1422 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u14 : (¬ v 780) := (Or.elim (step1706 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u15 : (¬ v 816) := (Or.elim (step1710 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u16 : (¬ v 960) := (Or.elim (step1718 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u17 : (¬ v 1200) := (Or.elim (step1730 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u18 : v 260 := (Or.elim (step21994 v input) (fun z => (False.elim (u12 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u8 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u4 z))) (fun tail => (False.elim (u11 tail))))))))))))
  have u19 : v 575 := (Or.elim (step22308 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (u9 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u13 tail))))))))
  have u20 : v 814 := (Or.elim (step27105 v input) (fun z => (False.elim (u15 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => tail))))
  have u21 : (¬ v 156) := (Or.elim (step254 v input) (fun z => z) (fun tail => (False.elim (tail u18))))
  have u22 : (¬ v 624) := (Or.elim (step614 v input) (fun z => (False.elim (z u18))) (fun tail => tail))
  have u23 : (¬ v 959) := (Or.elim (step1429 v input) (fun z => (False.elim (z u19))) (fun tail => tail))
  have u24 : (¬ v 1018) := (Or.elim (step1888 v input) (fun z => (False.elim (z u20))) (fun tail => tail))
  have u25 : (¬ v 1358) := (Or.elim (step1900 v input) (fun z => (False.elim (z u20))) (fun tail => tail))
  have u26 : v 622 := (Or.elim (step22068 v input) (fun z => (False.elim (z u19))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u22 tail))))))))
  have u27 : v 1360 := (Or.elim (step22199 v input) (fun z => (False.elim (u12 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u25 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u4 z))) (fun tail => (False.elim (u11 tail))))))))))))
  have u28 : v 1040 := (Or.elim (step27226 v input) (fun z => (False.elim (z u26))) (fun tail => (Or.elim tail (fun z => (False.elim (u14 z))) (fun tail => tail))))
  have u29 : (¬ v 1020) := (Or.elim (step2162 v input) (fun z => z) (fun tail => (False.elim (tail u27))))
  have u30 : (¬ v 1008) := (Or.elim (step2134 v input) (fun z => z) (fun tail => (False.elim (tail u28))))
  have u31 : v 1085 := (Or.elim (step26858 v input) (fun z => (False.elim (u11 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u24 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u29 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u25 z))) (fun tail => (False.elim (u4 tail))))))))))))))))
  have u32 : (¬ v 155) := (Or.elim (step22360 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (False.elim (u30 tail))))))))
  have u33 : v 958 := (Or.elim (step22210 v input) (fun z => (False.elim (z u31))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u23 z))) (fun tail => (False.elim (u16 tail))))))))
  have u34 : (¬ v 318) := (Or.elim (step21982 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u32 z))) (fun tail => (False.elim (u21 tail))))))))
  have u35 : v 1197 := (Or.elim (step27201 v input) (fun z => (False.elim (z u33))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u17 tail))))))
  have u36 : (¬ v 1260) := (Or.elim (step27178 v input) (fun z => (False.elim (u34 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => tail))))
  have u37 : (¬ v 1257) := (Or.elim (step2331 v input) (fun z => (False.elim (z u35))) (fun tail => tail))
  exact (Or.elim (step27150 v input) (fun z => (False.elim (u37 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u36 z))) (fun tail => (False.elim (tail h4))))))

theorem step27600 (v : Nat → Prop) (input : SourceCNF v) : v 1260 ∨ (¬ v 1006) ∨ (¬ v 1197) := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1260) := fun z => denied (Or.inl z)
  have h1 : v 1006 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : v 1197 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr z)))
  have u0 : v 1257 := (Or.elim (step27146 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (z h1))) (fun tail => (False.elim (h0 tail))))))
  exact (Or.elim (step2331 v input) (fun z => (False.elim (z h2))) (fun tail => (False.elim (tail u0))))

theorem step27603 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 959) ∨ v 1005 ∨ (¬ v 1197) ∨ v 1677 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 959 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1005) := fun z => denied (Or.inr (Or.inl z))
  have h2 : v 1197 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inl z))))
  have h3 : (¬ v 1677) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : (¬ v 1257) := (Or.elim (step2331 v input) (fun z => (False.elim (z h2))) (fun tail => tail))
  have u1 : v 1600 := (Or.elim (step27233 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h2))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (h4 tail))))))))))))
  have u2 : v 1678 := (Or.elim (step21585 v input) (fun z => (False.elim (z u1))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h4 tail))))))))
  have u3 : (¬ v 1006) := (Or.elim (step2156 v input) (fun z => z) (fun tail => (False.elim (tail u2))))
  have u4 : v 1260 := (Or.elim (step27150 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (tail u2))))))
  have u5 : v 1008 := (Or.elim (step22364 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => tail))))))
  exact (Or.elim (step2146 v input) (fun z => (False.elim (z u5))) (fun tail => (False.elim (tail u4))))

theorem step27605 (v : Nat → Prop) (input : SourceCNF v) : v 497 ∨ v 479 ∨ v 500 ∨ v 542 ∨ v 543 ∨ (¬ v 1017) := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 497) := fun z => denied (Or.inl z)
  have h1 : (¬ v 479) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 500) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 542) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 543) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : v 1017 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have u0 : (¬ v 477) := (Or.elim (step1219 v input) (fun z => z) (fun tail => (False.elim (tail h5))))
  have u1 : v 544 := (Or.elim (step21306 v input) (fun z => (False.elim (z h5))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => tail))))))
  have u2 : v 498 := (Or.elim (step27139 v input) (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => tail))))
  have u3 : v 478 := (Or.elim (step21813 v input) (fun z => (False.elim (z u1))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h1 tail))))))))
  exact (Or.elim (step1184 v input) (fun z => (False.elim (z u3))) (fun tail => (False.elim (tail u2))))

theorem step27607 (v : Nat → Prop) (input : SourceCNF v) : v 255 ∨ v 142 ∨ v 144 ∨ v 240 ∨ v 253 ∨ (¬ v 318) := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 255) := fun z => denied (Or.inl z)
  have h1 : (¬ v 142) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 144) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 240) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 253) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : v 318 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have u0 : v 141 := (Or.elim (step27141 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h2 tail))))))
  have u1 : v 256 := (Or.elim (step22006 v input) (fun z => (False.elim (z h5))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => tail))))))
  have u2 : (¬ v 190) := (Or.elim (step392 v input) (fun z => z) (fun tail => (False.elim (tail h5))))
  have u3 : (¬ v 238) := (Or.elim (step516 v input) (fun z => z) (fun tail => (False.elim (tail h5))))
  have u4 : (¬ v 189) := (Or.elim (step219 v input) (fun z => (False.elim (z u0))) (fun tail => tail))
  have u5 : (¬ v 237) := (Or.elim (step223 v input) (fun z => (False.elim (z u0))) (fun tail => tail))
  have u6 : v 191 := (Or.elim (step22055 v input) (fun z => (False.elim (z u1))) (fun tail => (Or.elim tail (fun z => (False.elim (u4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => tail))))))
  exact (Or.elim (step22374 v input) (fun z => (False.elim (z u6))) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step27611 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1150) ∨ v 1437 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1150 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr z))
  have u0 : (¬ v 1438) := (Or.elim (step2300 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step27140 v input) (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (u0 tail))))))

theorem step27613 (v : Nat → Prop) (input : SourceCNF v) : v 468 ∨ v 467 ∨ v 498 ∨ v 500 ∨ v 777 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 468) := fun z => denied (Or.inl z)
  have h1 : (¬ v 467) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 498) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 500) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 777) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 466) := (Or.elim (step27155 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))
  have u1 : v 497 := (Or.elim (step27139 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h2 tail))))))
  exact (Or.elim (step21722 v input) (fun z => (False.elim (z u1))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step27615 (v : Nat → Prop) (input : SourceCNF v) : v 1630 ∨ v 765 ∨ v 766 ∨ v 1437 ∨ v 1438 ∨ v 1629 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1630) := fun z => denied (Or.inl z)
  have h1 : (¬ v 765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 766) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1437) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1629) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1440 := (Or.elim (step27140 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (h4 tail))))))
  have u1 : (¬ v 768) := (Or.elim (step1802 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u2 : (¬ v 1632) := (Or.elim (step2566 v input) (fun z => (False.elim (z u0))) (fun tail => tail))
  exact (Or.elim (step22145 v input) (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (u2 tail))))))))))))

theorem step27616 (v : Nat → Prop) (input : SourceCNF v) : v 1437 ∨ (¬ v 621) ∨ (¬ v 1920) ∨ v 1923 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1437) := fun z => denied (Or.inl z)
  have h1 : v 621 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : v 1920 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inl z))))
  have h3 : (¬ v 1923) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1440) := (Or.elim (step2574 v input) (fun z => z) (fun tail => (False.elim (tail h2))))
  have u1 : (¬ v 1924) := (Or.elim (step2770 v input) (fun z => (False.elim (z h2))) (fun tail => tail))
  have u2 : v 1438 := (Or.elim (step27140 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => tail))))
  have u3 : v 1922 := (Or.elim (step21459 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u1 tail))))))))
  exact (Or.elim (step2576 v input) (fun z => (False.elim (z u2))) (fun tail => (False.elim (tail u3))))

theorem step27619 (v : Nat → Prop) (input : SourceCNF v) : v 611 ∨ v 285 ∨ v 288 ∨ v 382 ∨ v 384 ∨ v 814 ∨ v 816 ∨ (¬ v 1020) := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 611) := fun z => denied (Or.inl z)
  have h1 : (¬ v 285) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 288) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 382) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 384) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 814) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h6 : (¬ v 816) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h7 : v 1020 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have u0 : v 813 := (Or.elim (step27105 v input) (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h5 tail))))))
  have u1 : (¬ v 381) := (Or.elim (step947 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u2 : (¬ v 609) := (Or.elim (step1491 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u3 : v 286 := (Or.elim (step21639 v input) (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h3 tail))))))))))))
  have u4 : v 610 := (Or.elim (step21429 v input) (fun z => (False.elim (z h7))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step664 v input) (fun z => (False.elim (z u3))) (fun tail => (False.elim (tail u4))))

theorem step27620 (v : Nat → Prop) (input : SourceCNF v) : v 1919 ∨ (¬ v 479) ∨ v 598 ∨ v 797 ∨ v 1150 ∨ (¬ v 1437) := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1919) := fun z => denied (Or.inl z)
  have h1 : v 479 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 598) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 797) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1150) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : v 1437 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have u0 : (¬ v 599) := (Or.elim (step1201 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  have u1 : (¬ v 799) := (Or.elim (step1213 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  have u2 : (¬ v 1151) := (Or.elim (step1225 v input) (fun z => (False.elim (z h1))) (fun tail => tail))
  have u3 : v 600 := (Or.elim (step21793 v input) (fun z => (False.elim (z h5))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => tail))))))
  have u4 : v 1152 := (Or.elim (step21893 v input) (fun z => (False.elim (z h5))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => tail))))))
  have u5 : v 798 := (Or.elim (step22014 v input) (fun z => (False.elim (z u3))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u1 tail))))))))
  have u6 : (¬ v 1920) := (Or.elim (step2310 v input) (fun z => (False.elim (z u4))) (fun tail => tail))
  have u7 : (¬ v 1918) := (Or.elim (step1880 v input) (fun z => (False.elim (z u5))) (fun tail => tail))
  exact (Or.elim (step21685 v input) (fun z => (False.elim (z h5))) (fun tail => (Or.elim tail (fun z => (False.elim (u7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (u6 tail))))))))

theorem step27627 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 958) ∨ (¬ v 429) ∨ (¬ v 1152) ∨ v 1533 ∨ v 1597 ∨ v 1919 ∨ v 1997 ∨ v 1999 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 958 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : v 429 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : v 1152 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inl z))))
  have h3 : (¬ v 1533) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1597) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1919) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h6 : (¬ v 1997) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h7 : (¬ v 1999) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have u0 : (¬ v 1920) := (Or.elim (step2310 v input) (fun z => (False.elim (z h2))) (fun tail => tail))
  have u1 : (¬ v 1536) := (Or.elim (step2306 v input) (fun z => (False.elim (z h2))) (fun tail => tail))
  have u2 : v 1918 := (Or.elim (step21680 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (u0 tail))))))))
  have u3 : v 2000 := (Or.elim (step21663 v input) (fun z => (False.elim (z u2))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => tail))))))
  have u4 : v 1535 := (Or.elim (step21655 v input) (fun z => (False.elim (z u2))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u1 tail))))))))
  have u5 : (¬ v 1600) := (Or.elim (step2670 v input) (fun z => z) (fun tail => (False.elim (tail u3))))
  have u6 : (¬ v 1599) := (Or.elim (step2617 v input) (fun z => (False.elim (z u4))) (fun tail => tail))
  exact (Or.elim (step22028 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (False.elim (u5 tail))))))))

theorem step27629 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 240) ∨ v 141 ∨ v 142 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 240 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 141) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 142) := fun z => denied (Or.inr (Or.inr z))
  have u0 : (¬ v 144) := (Or.elim (step226 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step27141 v input) (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (u0 tail))))))

theorem step27633 (v : Nat → Prop) (input : SourceCNF v) : v 467 ∨ v 466 ∨ v 498 ∨ v 500 ∨ (¬ v 780) := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 467) := fun z => denied (Or.inl z)
  have h1 : (¬ v 466) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 498) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 500) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : v 780 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 468) := (Or.elim (step1162 v input) (fun z => z) (fun tail => (False.elim (tail h4))))
  have u1 : v 497 := (Or.elim (step27139 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h2 tail))))))
  exact (Or.elim (step21722 v input) (fun z => (False.elim (z u1))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (u0 tail))))))))
end Pair154Certificate
