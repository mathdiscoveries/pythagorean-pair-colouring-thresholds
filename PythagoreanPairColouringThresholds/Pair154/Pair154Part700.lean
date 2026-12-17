/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part699

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step27085 (v : Nat → Prop) (input : SourceCNF v) : v 1679 ∨ v 477 ∨ v 478 ∨ v 479 ∨ v 720 ∨ (¬ v 777) ∨ (¬ v 897) ∨ v 960 ∨ v 1197 ∨ v 1200 ∨ (¬ v 1257) := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1679) := fun z => denied (Or.inl z)
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : v 777 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h6 : v 897 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have h7 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have h8 : (¬ v 1197) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have h9 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have h10 : v 1257 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u2 : (¬ v 717) := (Or.elim (step1711 v input) (fun z => z) (fun tail => (False.elim (tail h6))))
  have u3 : (¬ v 1017) := (Or.elim (step2007 v input) (fun z => (False.elim (z h6))) (fun tail => tail))
  have u4 : (¬ v 958) := (Or.elim (step22349 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h8 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h9 tail))))))))
  have u5 : (¬ v 718) := (Or.elim (step22347 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h8 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h9 tail))))))))
  have u6 : (¬ v 429) := (Or.elim (step1111 v input) (fun z => z) (fun tail => (False.elim (tail h10))))
  have u7 : (¬ v 1005) := (Or.elim (step2143 v input) (fun z => z) (fun tail => (False.elim (tail h10))))
  have u8 : (¬ v 1677) := (Or.elim (step2415 v input) (fun z => (False.elim (z h10))) (fun tail => tail))
  have u9 : (¬ v 1020) := (Or.elim (step21819 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  have u10 : (¬ v 575) := (Or.elim (step22326 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (False.elim (h4 tail))))))))
  have u11 : (¬ v 959) := (Or.elim (step22329 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (False.elim (h4 tail))))))))
  have u12 : (¬ v 1091) := (Or.elim (step22331 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (False.elim (h4 tail))))))))
  have u13 : (¬ v 1008) := (Or.elim (step27071 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h5))) (fun tail => (Or.elim tail (fun z => (False.elim (u12 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u8 z))) (fun tail => (False.elim (h0 tail))))))))))))
  have u14 : (¬ v 574) := (Or.elim (step27084 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h5))) (fun tail => (Or.elim tail (fun z => (False.elim (z h6))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h8 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h9 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h10))) (fun tail => (False.elim (h0 tail))))))))))))))))))))))))
  have u15 : v 576 := (Or.elim (step22323 v input) (fun z => (False.elim (h7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u14 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u4 z))) (fun tail => (False.elim (u11 tail))))))))))))
  have u16 : (¬ v 432) := (Or.elim (step1098 v input) (fun z => z) (fun tail => (False.elim (tail u15))))
  have u17 : v 1678 := (Or.elim (step21579 v input) (fun z => (False.elim (z u15))) (fun tail => (Or.elim tail (fun z => (False.elim (u8 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h0 tail))))))))
  have u18 : v 430 := (Or.elim (step22341 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u16 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (False.elim (h4 tail))))))))))))
  have u19 : (¬ v 1006) := (Or.elim (step2156 v input) (fun z => z) (fun tail => (False.elim (tail u17))))
  have u20 : (¬ v 1018) := (Or.elim (step1108 v input) (fun z => (False.elim (z u18))) (fun tail => tail))
  exact (Or.elim (step22372 v input) (fun z => (False.elim (u20 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u19 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (False.elim (u9 tail))))))))))))

theorem step27086 (v : Nat → Prop) (input : SourceCNF v) : v 1008 ∨ v 336 ∨ v 671 ∨ v 720 ∨ (¬ v 777) ∨ (¬ v 897) ∨ v 922 ∨ v 923 ∨ v 1005 ∨ v 1197 ∨ v 1200 ∨ v 1341 ∨ (¬ v 1679) ∨ v 1697 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1008) := fun z => denied (Or.inl z)
  have h2 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : v 777 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h5 : v 897 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h6 : (¬ v 922) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h7 : (¬ v 923) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have h8 : (¬ v 1005) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have h9 : (¬ v 1197) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have h10 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have h11 : (¬ v 1341) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have h12 : v 1679 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1259) := (Or.elim (step2409 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u2 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u3 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u4 : v 1006 := (Or.elim (step22370 v input) (fun z => (False.elim (z h12))) (fun tail => (Or.elim tail (fun z => (False.elim (h8 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h0 tail))))))))
  have u5 : (¬ v 477) := (Or.elim (step1215 v input) (fun z => z) (fun tail => (False.elim (tail h5))))
  have u6 : (¬ v 717) := (Or.elim (step1711 v input) (fun z => z) (fun tail => (False.elim (tail h5))))
  have u7 : (¬ v 1597) := (Or.elim (step1823 v input) (fun z => (False.elim (z h4))) (fun tail => tail))
  have u8 : (¬ v 669) := (Or.elim (step1607 v input) (fun z => z) (fun tail => (False.elim (tail h4))))
  have u9 : (¬ v 895) := (Or.elim (step2001 v input) (fun z => z) (fun tail => (False.elim (tail h12))))
  have u10 : (¬ v 1343) := (Or.elim (step2477 v input) (fun z => z) (fun tail => (False.elim (tail h12))))
  have u11 : (¬ v 1599) := (Or.elim (step2661 v input) (fun z => z) (fun tail => (False.elim (tail h12))))
  have u12 : (¬ v 1819) := (Or.elim (step2697 v input) (fun z => (False.elim (z h12))) (fun tail => tail))
  have u13 : (¬ v 1498) := (Or.elim (step22354 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h9 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (False.elim (h10 tail))))))))
  have u14 : (¬ v 718) := (Or.elim (step22347 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h9 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (False.elim (h10 tail))))))))
  have u15 : (¬ v 1818) := (Or.elim (step22356 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h9 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (False.elim (h10 tail))))))))
  have u16 : (¬ v 1358) := (Or.elim (step22353 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h9 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (False.elim (h10 tail))))))))
  have u17 : (¬ v 754) := (Or.elim (step1764 v input) (fun z => z) (fun tail => (False.elim (tail u4))))
  have u18 : (¬ v 1018) := (Or.elim (step2128 v input) (fun z => (False.elim (z u4))) (fun tail => tail))
  have u19 : (¬ v 1038) := (Or.elim (step2132 v input) (fun z => (False.elim (z u4))) (fun tail => tail))
  have u20 : (¬ v 1090) := (Or.elim (step2136 v input) (fun z => (False.elim (z u4))) (fun tail => tail))
  have u21 : (¬ v 1342) := (Or.elim (step2148 v input) (fun z => (False.elim (z u4))) (fun tail => tail))
  have u22 : v 1600 := (Or.elim (step22358 v input) (fun z => (False.elim (u7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h9 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h10 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => tail))))))))))
  have u23 : (¬ v 1539) := (Or.elim (step22333 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u14 z))) (fun tail => (False.elim (h3 tail))))))))
  have u24 : (¬ v 1091) := (Or.elim (step22331 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u14 z))) (fun tail => (False.elim (h3 tail))))))))
  have u25 : (¬ v 755) := (Or.elim (step22327 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u14 z))) (fun tail => (False.elim (h3 tail))))))))
  have u26 : v 756 := (Or.elim (step22038 v input) (fun z => (False.elim (z h4))) (fun tail => (Or.elim tail (fun z => (False.elim (u17 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u25 z))) (fun tail => tail))))))
  have u27 : v 1040 := (Or.elim (step22298 v input) (fun z => (False.elim (z h4))) (fun tail => (Or.elim tail (fun z => (False.elim (u19 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => tail))))))
  have u28 : (¬ v 1360) := (Or.elim (step22106 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h11 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u21 z))) (fun tail => (False.elim (u10 tail))))))))
  have u29 : (¬ v 780) := (Or.elim (step1826 v input) (fun z => z) (fun tail => (False.elim (tail u22))))
  have u30 : (¬ v 960) := (Or.elim (step2118 v input) (fun z => z) (fun tail => (False.elim (tail u22))))
  have u31 : (¬ v 1260) := (Or.elim (step1774 v input) (fun z => (False.elim (z u26))) (fun tail => tail))
  have u32 : (¬ v 1092) := (Or.elim (step2174 v input) (fun z => (False.elim (z u27))) (fun tail => tail))
  have u33 : (¬ v 478) := (Or.elim (step26926 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h4))) (fun tail => (Or.elim tail (fun z => (False.elim (u29 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u30 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h9 z))) (fun tail => (False.elim (h10 tail))))))))))))))
  have u34 : v 1257 := (Or.elim (step22130 v input) (fun z => (False.elim (z u4))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (u31 tail))))))))
  have u35 : v 1820 := (Or.elim (step22244 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u20 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u24 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u32 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u15 z))) (fun tail => (False.elim (u12 tail))))))))))))
  have u36 : (¬ v 479) := (Or.elim (step27070 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h4))) (fun tail => (Or.elim tail (fun z => (False.elim (u29 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u30 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h9 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h10 z))) (fun tail => (False.elim (tail u34))))))))))))))))))
  have u37 : (¬ v 924) := (Or.elim (step2046 v input) (fun z => z) (fun tail => (False.elim (tail u35))))
  have u38 : (¬ v 1020) := (Or.elim (step21819 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u33 z))) (fun tail => (False.elim (u36 tail))))))))
  have u39 : (¬ v 1537) := (Or.elim (step21760 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (False.elim (u37 tail))))))))
  have u40 : v 1538 := (Or.elim (step22114 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h11 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u21 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u39 z))) (fun tail => (False.elim (u23 tail))))))))))))
  have u41 : (¬ v 526) := (Or.elim (step1324 v input) (fun z => z) (fun tail => (False.elim (tail u40))))
  have u42 : (¬ v 1698) := (Or.elim (step2632 v input) (fun z => (False.elim (z u40))) (fun tail => tail))
  have u43 : v 1700 := (Or.elim (step17810 v input) (fun z => (False.elim (u16 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u18 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u38 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u28 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u42 z))) (fun tail => tail))))))))))
  have u44 : (¬ v 1500) := (Or.elim (step2598 v input) (fun z => z) (fun tail => (False.elim (tail u43))))
  have u45 : v 670 := (Or.elim (step21702 v input) (fun z => (False.elim (z u43))) (fun tail => (Or.elim tail (fun z => (False.elim (u8 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h2 tail))))))))
  have u46 : v 1499 := (Or.elim (step22046 v input) (fun z => (False.elim (z h5))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u44 tail))))))))
  have u47 : (¬ v 894) := (Or.elim (step1616 v input) (fun z => (False.elim (z u45))) (fun tail => tail))
  have u48 : (¬ v 527) := (Or.elim (step1321 v input) (fun z => z) (fun tail => (False.elim (tail u46))))
  have u49 : v 893 := (Or.elim (step21562 v input) (fun z => (False.elim (z u27))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u47 z))) (fun tail => (False.elim (u9 tail))))))))
  have u50 : v 525 := (Or.elim (step21710 v input) (fun z => (False.elim (z u27))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u41 z))) (fun tail => (False.elim (u48 tail))))))))
  exact (Or.elim (step1307 v input) (fun z => (False.elim (z u50))) (fun tail => (False.elim (tail u49))))

theorem step27087 (v : Nat → Prop) (input : SourceCNF v) : v 574 ∨ v 477 ∨ v 720 ∨ (¬ v 777) ∨ v 780 ∨ v 960 ∨ v 1197 ∨ v 1200 ∨ (¬ v 1257) := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 574) := fun z => denied (Or.inl z)
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : v 777 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h4 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h6 : (¬ v 1197) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h7 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have h8 : v 1257 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u2 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u3 : (¬ v 1597) := (Or.elim (step1823 v input) (fun z => (False.elim (z h3))) (fun tail => tail))
  have u4 : (¬ v 621) := (Or.elim (step1507 v input) (fun z => z) (fun tail => (False.elim (tail h3))))
  have u5 : (¬ v 717) := (Or.elim (step1703 v input) (fun z => z) (fun tail => (False.elim (tail h3))))
  have u6 : (¬ v 479) := (Or.elim (step27070 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (False.elim (tail h8))))))))))))))))))
  have u7 : (¬ v 429) := (Or.elim (step1111 v input) (fun z => z) (fun tail => (False.elim (tail h8))))
  have u8 : (¬ v 1005) := (Or.elim (step2143 v input) (fun z => z) (fun tail => (False.elim (tail h8))))
  have u9 : (¬ v 478) := (Or.elim (step26926 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (False.elim (h7 tail))))))))))))))
  have u10 : (¬ v 900) := (Or.elim (step27009 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (False.elim (h7 tail))))))))))))))))
  have u11 : (¬ v 958) := (Or.elim (step22349 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h7 tail))))))))
  have u12 : (¬ v 898) := (Or.elim (step22348 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h7 tail))))))))
  have u13 : (¬ v 718) := (Or.elim (step22347 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h7 tail))))))))
  have u14 : (¬ v 638) := (Or.elim (step22346 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h7 tail))))))))
  have u15 : (¬ v 1358) := (Or.elim (step22353 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h7 tail))))))))
  have u16 : (¬ v 1020) := (Or.elim (step21819 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u9 z))) (fun tail => (False.elim (u6 tail))))))))
  have u17 : v 897 := (Or.elim (step22342 v input) (fun z => (False.elim (u10 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u12 tail))))))))))))
  have u18 : (¬ v 539) := (Or.elim (step22325 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (False.elim (h2 tail))))))))
  have u19 : (¬ v 959) := (Or.elim (step22329 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (False.elim (h2 tail))))))))
  have u20 : v 576 := (Or.elim (step20078 v input) (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u11 tail))))))))))))
  have u21 : (¬ v 537) := (Or.elim (step1339 v input) (fun z => z) (fun tail => (False.elim (tail u17))))
  have u22 : (¬ v 1017) := (Or.elim (step2007 v input) (fun z => (False.elim (z u17))) (fun tail => tail))
  have u23 : v 1679 := (Or.elim (step27085 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u9 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (z u17))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (False.elim (tail h8))))))))))))))))))))))
  have u24 : (¬ v 1277) := (Or.elim (step22213 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u19 z))) (fun tail => (False.elim (h5 tail))))))))
  have u25 : (¬ v 432) := (Or.elim (step1098 v input) (fun z => z) (fun tail => (False.elim (tail u20))))
  have u26 : (¬ v 624) := (Or.elim (step1414 v input) (fun z => (False.elim (z u20))) (fun tail => tail))
  have u27 : (¬ v 1360) := (Or.elim (step1446 v input) (fun z => (False.elim (z u20))) (fun tail => tail))
  have u28 : (¬ v 1343) := (Or.elim (step2477 v input) (fun z => z) (fun tail => (False.elim (tail u23))))
  have u29 : (¬ v 1599) := (Or.elim (step2661 v input) (fun z => z) (fun tail => (False.elim (tail u23))))
  have u30 : v 430 := (Or.elim (step22341 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u25 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (False.elim (h2 tail))))))))))))
  have u31 : v 1600 := (Or.elim (step22358 v input) (fun z => (False.elim (u3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u29 z))) (fun tail => tail))))))))))
  have u32 : (¬ v 538) := (Or.elim (step1092 v input) (fun z => (False.elim (z u30))) (fun tail => tail))
  have u33 : (¬ v 922) := (Or.elim (step1104 v input) (fun z => (False.elim (z u30))) (fun tail => tail))
  have u34 : (¬ v 1018) := (Or.elim (step1108 v input) (fun z => (False.elim (z u30))) (fun tail => tail))
  have u35 : (¬ v 336) := (Or.elim (step21746 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u21 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u32 z))) (fun tail => (False.elim (u18 tail))))))))
  have u36 : (¬ v 1697) := (Or.elim (step3374 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u34 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u16 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u15 z))) (fun tail => (False.elim (u27 tail))))))))))
  have u37 : (¬ v 923) := (Or.elim (step22180 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u22 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u34 z))) (fun tail => (False.elim (u16 tail))))))))
  have u38 : v 1357 := (Or.elim (step22200 v input) (fun z => (False.elim (u34 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u22 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u16 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u15 z))) (fun tail => (False.elim (u27 tail))))))))))))
  have u39 : (¬ v 637) := (Or.elim (step1559 v input) (fun z => z) (fun tail => (False.elim (tail u38))))
  have u40 : (¬ v 1341) := (Or.elim (step2451 v input) (fun z => z) (fun tail => (False.elim (tail u38))))
  have u41 : v 639 := (Or.elim (step21838 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u9 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u39 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u14 z))) (fun tail => tail))))))))))
  have u42 : (¬ v 671) := (Or.elim (step1541 v input) (fun z => (False.elim (z u41))) (fun tail => tail))
  have u43 : v 1008 := (Or.elim (step27086 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u35 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u42 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (z u17))) (fun tail => (Or.elim tail (fun z => (False.elim (u33 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u37 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u8 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u40 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z u23))) (fun tail => (False.elim (u36 tail))))))))))))))))))))))))))))
  have u44 : (¬ v 1040) := (Or.elim (step2134 v input) (fun z => (False.elim (z u43))) (fun tail => tail))
  have u45 : v 1342 := (Or.elim (step22105 v input) (fun z => (False.elim (z u43))) (fun tail => (Or.elim tail (fun z => (False.elim (u40 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u28 tail))))))))
  have u46 : v 1038 := (Or.elim (step22298 v input) (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (False.elim (u44 tail))))))))
  have u47 : (¬ v 1278) := (Or.elim (step2432 v input) (fun z => z) (fun tail => (False.elim (tail u45))))
  have u48 : (¬ v 622) := (Or.elim (step1520 v input) (fun z => z) (fun tail => (False.elim (tail u46))))
  have u49 : v 1279 := (Or.elim (step21911 v input) (fun z => (False.elim (z u31))) (fun tail => (Or.elim tail (fun z => (False.elim (u24 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u47 z))) (fun tail => tail))))))
  exact (Or.elim (step22073 v input) (fun z => (False.elim (z u49))) (fun tail => (Or.elim tail (fun z => (False.elim (u4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u48 z))) (fun tail => (False.elim (u26 tail))))))))

theorem step27088 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1008) ∨ v 317 ∨ v 397 ∨ v 477 ∨ v 478 ∨ v 479 ∨ (¬ v 574) ∨ v 720 ∨ (¬ v 777) ∨ v 780 ∨ v 1005 ∨ v 1197 ∨ v 1200 ∨ v 1277 ∨ (¬ v 1679) := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1008 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h3 : (¬ v 477) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h6 : v 574 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have h7 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have h8 : v 777 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have h10 : (¬ v 1005) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have h11 : (¬ v 1197) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have h12 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have h13 : (¬ v 1277) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have h14 : v 1679 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 319) := (Or.elim (step781 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u2 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u3 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u4 : (¬ v 156) := (Or.elim (step262 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u5 : (¬ v 420) := (Or.elim (step1074 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u6 : (¬ v 756) := (Or.elim (step1766 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u7 : (¬ v 1020) := (Or.elim (step2130 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u8 : (¬ v 1040) := (Or.elim (step2134 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u9 : (¬ v 1092) := (Or.elim (step2138 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u10 : (¬ v 1260) := (Or.elim (step2146 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u11 : (¬ v 1343) := (Or.elim (step2477 v input) (fun z => z) (fun tail => (False.elim (tail h14))))
  have u12 : (¬ v 1599) := (Or.elim (step2661 v input) (fun z => z) (fun tail => (False.elim (tail h14))))
  have u13 : (¬ v 1819) := (Or.elim (step2697 v input) (fun z => (False.elim (z h14))) (fun tail => tail))
  have u14 : (¬ v 189) := (Or.elim (step411 v input) (fun z => z) (fun tail => (False.elim (tail h8))))
  have u15 : (¬ v 1597) := (Or.elim (step1823 v input) (fun z => (False.elim (z h8))) (fun tail => tail))
  have u16 : (¬ v 621) := (Or.elim (step1507 v input) (fun z => z) (fun tail => (False.elim (tail h8))))
  have u17 : (¬ v 717) := (Or.elim (step1703 v input) (fun z => z) (fun tail => (False.elim (tail h8))))
  have u18 : (¬ v 238) := (Or.elim (step532 v input) (fun z => z) (fun tail => (False.elim (tail h6))))
  have u19 : (¬ v 1358) := (Or.elim (step1444 v input) (fun z => (False.elim (z h6))) (fun tail => tail))
  have u20 : (¬ v 622) := (Or.elim (step1412 v input) (fun z => (False.elim (z h6))) (fun tail => tail))
  have u21 : (¬ v 718) := (Or.elim (step1420 v input) (fun z => (False.elim (z h6))) (fun tail => tail))
  have u22 : (¬ v 900) := (Or.elim (step21818 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  have u23 : (¬ v 898) := (Or.elim (step22348 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h11 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (False.elim (h12 tail))))))))
  have u24 : (¬ v 1818) := (Or.elim (step22356 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h11 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (False.elim (h12 tail))))))))
  have u25 : (¬ v 638) := (Or.elim (step22346 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h11 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (False.elim (h12 tail))))))))
  have u26 : v 1038 := (Or.elim (step22298 v input) (fun z => (False.elim (z h8))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (False.elim (u8 tail))))))))
  have u27 : v 1257 := (Or.elim (step8044 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h11 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h12 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u10 tail))))))))))
  have u28 : v 1600 := (Or.elim (step22358 v input) (fun z => (False.elim (u15 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h11 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h12 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u12 z))) (fun tail => tail))))))))))
  have u29 : (¬ v 1091) := (Or.elim (step22331 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u17 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u21 z))) (fun tail => (False.elim (h7 tail))))))))
  have u30 : (¬ v 755) := (Or.elim (step22327 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u17 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u21 z))) (fun tail => (False.elim (h7 tail))))))))
  have u31 : v 897 := (Or.elim (step22342 v input) (fun z => (False.elim (u22 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u17 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u21 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u23 tail))))))))))))
  have u32 : (¬ v 1090) := (Or.elim (step2172 v input) (fun z => (False.elim (z u26))) (fun tail => tail))
  have u33 : v 754 := (Or.elim (step22041 v input) (fun z => (False.elim (z u27))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u30 z))) (fun tail => (False.elim (u6 tail))))))))
  have u34 : v 1820 := (Or.elim (step22244 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u32 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u29 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u9 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u24 z))) (fun tail => (False.elim (u13 tail))))))))))))
  have u35 : (¬ v 1017) := (Or.elim (step2007 v input) (fun z => (False.elim (z u31))) (fun tail => tail))
  have u36 : (¬ v 417) := (Or.elim (step22236 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u32 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u29 z))) (fun tail => (False.elim (u9 tail))))))))
  have u37 : (¬ v 190) := (Or.elim (step408 v input) (fun z => z) (fun tail => (False.elim (tail u33))))
  have u38 : (¬ v 624) := (Or.elim (step1530 v input) (fun z => z) (fun tail => (False.elim (tail u34))))
  have u39 : (¬ v 237) := (Or.elim (step26706 v input) (fun z => (False.elim (z h14))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u36 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u16 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u20 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h10 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z u26))) (fun tail => (Or.elim tail (fun z => (False.elim (u29 z))) (fun tail => (False.elim (u24 tail))))))))))))))))))
  have u40 : (¬ v 1279) := (Or.elim (step22073 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u16 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u20 z))) (fun tail => (False.elim (u38 tail))))))))
  have u41 : (¬ v 419) := (Or.elim (step22066 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u16 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u20 z))) (fun tail => (False.elim (u38 tail))))))))
  have u42 : v 240 := (Or.elim (step22389 v input) (fun z => (False.elim (u16 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u39 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u18 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u20 z))) (fun tail => (False.elim (u38 tail))))))))))))
  have u43 : (¬ v 260) := (Or.elim (step9411 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u39 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u18 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u16 z))) (fun tail => (False.elim (u20 tail))))))))))
  have u44 : v 1278 := (Or.elim (step21911 v input) (fun z => (False.elim (z u28))) (fun tail => (Or.elim tail (fun z => (False.elim (h13 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u40 tail))))))))
  have u45 : (¬ v 142) := (Or.elim (step22279 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u36 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u41 z))) (fun tail => (False.elim (u5 tail))))))))
  have u46 : v 191 := (Or.elim (step22054 v input) (fun z => (False.elim (z u42))) (fun tail => (Or.elim tail (fun z => (False.elim (u14 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u37 z))) (fun tail => tail))))))
  have u47 : v 318 := (Or.elim (step22266 v input) (fun z => (False.elim (z u42))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u1 tail))))))))
  have u48 : (¬ v 1342) := (Or.elim (step2432 v input) (fun z => (False.elim (z u44))) (fun tail => tail))
  have u49 : v 141 := (Or.elim (step22983 v input) (fun z => (False.elim (u37 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u45 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u14 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u39 z))) (fun tail => (False.elim (u18 tail))))))))))))
  have u50 : (¬ v 207) := (Or.elim (step377 v input) (fun z => (False.elim (z u46))) (fun tail => tail))
  have u51 : v 1341 := (Or.elim (step22105 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u48 z))) (fun tail => (False.elim (u11 tail))))))))
  have u52 : (¬ v 153) := (Or.elim (step211 v input) (fun z => (False.elim (z u49))) (fun tail => tail))
  have u53 : (¬ v 637) := (Or.elim (step239 v input) (fun z => (False.elim (z u49))) (fun tail => tail))
  have u54 : (¬ v 205) := (Or.elim (step451 v input) (fun z => z) (fun tail => (False.elim (tail u51))))
  have u55 : (¬ v 1357) := (Or.elim (step2451 v input) (fun z => (False.elim (z u51))) (fun tail => tail))
  have u56 : v 155 := (Or.elim (step21982 v input) (fun z => (False.elim (z u47))) (fun tail => (Or.elim tail (fun z => (False.elim (u52 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u4 tail))))))))
  have u57 : v 639 := (Or.elim (step21838 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u53 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u25 z))) (fun tail => tail))))))))))
  have u58 : v 1018 := (Or.elim (step22176 v input) (fun z => (False.elim (z u56))) (fun tail => (Or.elim tail (fun z => (False.elim (u35 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u7 tail))))))))
  have u59 : v 1360 := (Or.elim (step22190 v input) (fun z => (False.elim (z u57))) (fun tail => (Or.elim tail (fun z => (False.elim (u55 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u19 z))) (fun tail => tail))))))
  have u60 : (¬ v 1698) := (Or.elim (step2168 v input) (fun z => (False.elim (z u58))) (fun tail => tail))
  have u61 : (¬ v 1700) := (Or.elim (step2490 v input) (fun z => (False.elim (z u59))) (fun tail => tail))
  have u62 : v 206 := (Or.elim (step21610 v input) (fun z => (False.elim (z u59))) (fun tail => (Or.elim tail (fun z => (False.elim (u54 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u50 tail))))))))
  have u63 : v 258 := (Or.elim (step6825 v input) (fun z => (False.elim (z h14))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u43 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u60 z))) (fun tail => (False.elim (u61 tail))))))))))
  exact (Or.elim (step444 v input) (fun z => (False.elim (z u62))) (fun tail => (False.elim (tail u63))))

theorem step27089 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1257) ∨ v 477 ∨ v 720 ∨ (¬ v 777) ∨ v 780 ∨ v 960 ∨ v 1197 ∨ v 1200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1257 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 720) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : v 777 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h4 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have h6 : (¬ v 1197) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h7 : (¬ v 1200) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1199) := (Or.elim (step2337 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u2 : (¬ v 1039) := (Or.elim (step2181 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  have u3 : (¬ v 317) := (Or.elim (step775 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u4 : (¬ v 429) := (Or.elim (step1111 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u5 : (¬ v 1005) := (Or.elim (step2143 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u6 : (¬ v 1737) := (Or.elim (step2419 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u7 : (¬ v 717) := (Or.elim (step1703 v input) (fun z => z) (fun tail => (False.elim (tail h3))))
  have u8 : (¬ v 1738) := (Or.elim (step22355 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h7 tail))))))))
  have u9 : (¬ v 1358) := (Or.elim (step22353 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h7 tail))))))))
  have u10 : (¬ v 638) := (Or.elim (step22346 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h7 tail))))))))
  have u11 : (¬ v 718) := (Or.elim (step22347 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h7 tail))))))))
  have u12 : (¬ v 898) := (Or.elim (step22348 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h7 tail))))))))
  have u13 : (¬ v 958) := (Or.elim (step22349 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h7 tail))))))))
  have u14 : (¬ v 900) := (Or.elim (step27009 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (False.elim (h7 tail))))))))))))))))
  have u15 : (¬ v 478) := (Or.elim (step26926 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (False.elim (h7 tail))))))))))))))
  have u16 : (¬ v 959) := (Or.elim (step22329 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (False.elim (h2 tail))))))))
  have u17 : (¬ v 755) := (Or.elim (step22327 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (False.elim (h2 tail))))))))
  have u18 : (¬ v 1091) := (Or.elim (step22331 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (False.elim (h2 tail))))))))
  have u19 : (¬ v 539) := (Or.elim (step22325 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (False.elim (h2 tail))))))))
  have u20 : v 897 := (Or.elim (step22342 v input) (fun z => (False.elim (u14 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u12 tail))))))))))))
  have u21 : (¬ v 1277) := (Or.elim (step22213 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u16 z))) (fun tail => (False.elim (h5 tail))))))))
  have u22 : (¬ v 397) := (Or.elim (step22203 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u16 z))) (fun tail => (False.elim (h5 tail))))))))
  have u23 : (¬ v 1389) := (Or.elim (step22214 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u16 z))) (fun tail => (False.elim (h5 tail))))))))
  have u24 : (¬ v 537) := (Or.elim (step1339 v input) (fun z => z) (fun tail => (False.elim (tail u20))))
  have u25 : (¬ v 1017) := (Or.elim (step2007 v input) (fun z => (False.elim (z u20))) (fun tail => tail))
  have u26 : v 574 := (Or.elim (step27087 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (False.elim (tail h0))))))))))))))))))
  have u27 : (¬ v 430) := (Or.elim (step1096 v input) (fun z => z) (fun tail => (False.elim (tail u26))))
  have u28 : v 432 := (Or.elim (step22341 v input) (fun z => (False.elim (u27 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (False.elim (h2 tail))))))))))))
  have u29 : (¬ v 1020) := (Or.elim (step1110 v input) (fun z => (False.elim (z u28))) (fun tail => tail))
  have u30 : v 538 := (Or.elim (step21747 v input) (fun z => (False.elim (z u28))) (fun tail => (Or.elim tail (fun z => (False.elim (u24 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u19 tail))))))))
  have u31 : (¬ v 286) := (Or.elim (step660 v input) (fun z => z) (fun tail => (False.elim (tail u30))))
  have u32 : (¬ v 610) := (Or.elim (step1332 v input) (fun z => (False.elim (z u30))) (fun tail => tail))
  have u33 : (¬ v 1506) := (Or.elim (step1352 v input) (fun z => (False.elim (z u30))) (fun tail => tail))
  have u34 : (¬ v 479) := (Or.elim (step27070 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (False.elim (tail h0))))))))))))))))))
  have u35 : v 1679 := (Or.elim (step27085 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u15 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u34 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (z u20))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (False.elim (tail h0))))))))))))))))))))))
  have u36 : (¬ v 288) := (Or.elim (step21806 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u15 z))) (fun tail => (False.elim (u34 tail))))))))
  have u37 : (¬ v 384) := (Or.elim (step21808 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u15 z))) (fun tail => (False.elim (u34 tail))))))))
  have u38 : (¬ v 611) := (Or.elim (step1501 v input) (fun z => z) (fun tail => (False.elim (tail u35))))
  have u39 : (¬ v 1008) := (Or.elim (step27088 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u22 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u15 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u34 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z u26))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h7 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u21 z))) (fun tail => (False.elim (tail u35))))))))))))))))))))))))))))))
  have u40 : v 1006 := (Or.elim (step22370 v input) (fun z => (False.elim (z u35))) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u39 tail))))))))
  have u41 : (¬ v 1390) := (Or.elim (step2152 v input) (fun z => (False.elim (z u40))) (fun tail => tail))
  have u42 : (¬ v 754) := (Or.elim (step1764 v input) (fun z => z) (fun tail => (False.elim (tail u40))))
  have u43 : (¬ v 1018) := (Or.elim (step2128 v input) (fun z => (False.elim (z u40))) (fun tail => tail))
  have u44 : (¬ v 1038) := (Or.elim (step2132 v input) (fun z => (False.elim (z u40))) (fun tail => tail))
  have u45 : (¬ v 1090) := (Or.elim (step2136 v input) (fun z => (False.elim (z u40))) (fun tail => tail))
  have u46 : v 756 := (Or.elim (step22041 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (u42 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u17 z))) (fun tail => tail))))))
  have u47 : v 1040 := (Or.elim (step22298 v input) (fun z => (False.elim (z h3))) (fun tail => (Or.elim tail (fun z => (False.elim (u44 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => tail))))))
  have u48 : (¬ v 1360) := (Or.elim (step1778 v input) (fun z => (False.elim (z u46))) (fun tail => tail))
  have u49 : (¬ v 1508) := (Or.elim (step2186 v input) (fun z => (False.elim (z u47))) (fun tail => tail))
  have u50 : (¬ v 1092) := (Or.elim (step2174 v input) (fun z => (False.elim (z u47))) (fun tail => tail))
  have u51 : v 1357 := (Or.elim (step22200 v input) (fun z => (False.elim (u43 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u25 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u29 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u9 z))) (fun tail => (False.elim (u48 tail))))))))))))
  have u52 : (¬ v 1505) := (Or.elim (step22242 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u45 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u18 z))) (fun tail => (False.elim (u50 tail))))))))
  have u53 : (¬ v 637) := (Or.elim (step1559 v input) (fun z => z) (fun tail => (False.elim (tail u51))))
  have u54 : (¬ v 813) := (Or.elim (step1899 v input) (fun z => z) (fun tail => (False.elim (tail u51))))
  have u55 : v 1392 := (Or.elim (step21905 v input) (fun z => (False.elim (u41 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u23 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u52 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u33 z))) (fun tail => (False.elim (u49 tail))))))))))))
  have u56 : v 639 := (Or.elim (step21838 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u15 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u34 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u53 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => tail))))))))))
  have u57 : v 1739 := (Or.elim (step21401 v input) (fun z => (False.elim (z u55))) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u8 z))) (fun tail => tail))))))
  have u58 : v 285 := (Or.elim (step21638 v input) (fun z => (False.elim (z u57))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u31 z))) (fun tail => (False.elim (u36 tail))))))))
  have u59 : (¬ v 381) := (Or.elim (step651 v input) (fun z => (False.elim (z u58))) (fun tail => tail))
  have u60 : (¬ v 609) := (Or.elim (step663 v input) (fun z => (False.elim (z u58))) (fun tail => tail))
  have u61 : v 382 := (Or.elim (step21598 v input) (fun z => (False.elim (z u56))) (fun tail => (Or.elim tail (fun z => (False.elim (u59 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u37 tail))))))))
  have u62 : (¬ v 816) := (Or.elim (step21428 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u60 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u32 z))) (fun tail => (False.elim (u38 tail))))))))
  have u63 : (¬ v 814) := (Or.elim (step948 v input) (fun z => (False.elim (z u61))) (fun tail => tail))
  exact (Or.elim (step21549 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (u54 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u63 z))) (fun tail => (False.elim (u62 tail))))))))

theorem step27093 (v : Nat → Prop) (input : SourceCNF v) : v 417 ∨ v 419 ∨ v 420 ∨ v 560 ∨ v 700 ∨ (¬ v 897) ∨ (¬ v 1677) := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 417) := fun z => denied (Or.inl z)
  have h1 : (¬ v 419) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 420) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 700) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : v 897 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have h6 : v 1677 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have u0 : (¬ v 558) := (Or.elim (step22284 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))
  have u1 : (¬ v 698) := (Or.elim (step22285 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))
  have u2 : v 559 := (Or.elim (step21971 v input) (fun z => (False.elim (z h5))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  have u3 : v 699 := (Or.elim (step22083 v input) (fun z => (False.elim (z h6))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h4 tail))))))))
  exact (Or.elim (step1373 v input) (fun z => (False.elim (z u2))) (fun tail => (False.elim (tail u3))))

theorem step27100 (v : Nat → Prop) (input : SourceCNF v) : v 1937 ∨ v 1938 ∨ v 1940 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1937) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1938) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1940) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  exact (Or.elim (step21146 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27101 (v : Nat → Prop) (input : SourceCNF v) : v 362 ∨ (¬ v 240) ∨ v 361 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 362) := fun z => denied (Or.inl z)
  have h1 : v 240 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 361) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 363) := (Or.elim (step921 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21334 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (u1 tail))))))))

theorem step27102 (v : Nat → Prop) (input : SourceCNF v) : v 362 ∨ (¬ v 336) ∨ v 361 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 362) := fun z => denied (Or.inl z)
  have h1 : v 336 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 361) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 363) := (Or.elim (step921 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21335 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (u1 tail))))))))

theorem step27103 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1248) ∨ v 361 ∨ v 362 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1248 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 361) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 362) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 363) := (Or.elim (step921 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21336 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u1 tail))))))))

theorem step27104 (v : Nat → Prop) (input : SourceCNF v) : v 138 ∨ v 137 ∨ v 139 ∨ v 361 ∨ v 362 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 138) := fun z => denied (Or.inl z)
  have h1 : (¬ v 137) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 139) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 361) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 362) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 363) := (Or.elim (step921 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21338 v input) (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (u1 tail))))))))))))

theorem step27105 (v : Nat → Prop) (input : SourceCNF v) : v 816 ∨ v 813 ∨ v 814 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 816) := fun z => denied (Or.inl z)
  have h1 : (¬ v 813) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 814) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  exact (Or.elim (step21549 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step27106 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 362) ∨ v 1245 ∨ v 1248 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 362 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1245) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1248) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1247) := (Or.elim (step2393 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21568 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27107 (v : Nat → Prop) (input : SourceCNF v) : v 1248 ∨ (¬ v 478) ∨ v 1245 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1248) := fun z => denied (Or.inl z)
  have h1 : v 478 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1245) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1247) := (Or.elim (step2393 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21569 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step27108 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 934) ∨ v 1245 ∨ v 1248 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 934 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1245) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1248) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1247) := (Or.elim (step2393 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21570 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27109 (v : Nat → Prop) (input : SourceCNF v) : v 1248 ∨ (¬ v 1150) ∨ v 1245 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1248) := fun z => denied (Or.inl z)
  have h1 : v 1150 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1245) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1247) := (Or.elim (step2393 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21571 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step27111 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1558) ∨ v 1245 ∨ v 1248 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1558 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1245) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1248) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1247) := (Or.elim (step2393 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21573 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27112 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1638) ∨ v 1245 ∨ v 1248 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1638 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1245) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1248) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1247) := (Or.elim (step2393 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21574 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27113 (v : Nat → Prop) (input : SourceCNF v) : v 517 ∨ v 519 ∨ v 520 ∨ v 1245 ∨ v 1248 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 517) := fun z => denied (Or.inl z)
  have h1 : (¬ v 519) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 520) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1245) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1248) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1247) := (Or.elim (step2393 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21575 v input) (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h4 tail))))))))))))

theorem step27114 (v : Nat → Prop) (input : SourceCNF v) : v 1245 ∨ v 1248 ∨ v 1661 ∨ v 1663 ∨ v 1664 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1245) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1248) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1661) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1663) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1664) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1247) := (Or.elim (step2393 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21576 v input) (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (h4 tail))))))))))))

theorem step27115 (v : Nat → Prop) (input : SourceCNF v) : v 1120 ∨ (¬ v 249) ∨ v 1118 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1120) := fun z => denied (Or.inl z)
  have h1 : v 249 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1118) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1119) := (Or.elim (step2265 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21762 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step27116 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 381) ∨ v 1118 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 381 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1119) := (Or.elim (step2265 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21763 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27117 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 405) ∨ v 1118 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 405 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1119) := (Or.elim (step2265 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21764 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27118 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 657) ∨ v 1118 ∨ v 1120 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 657 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1118) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1120) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1119) := (Or.elim (step2265 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step21765 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))
end Pair154Certificate
