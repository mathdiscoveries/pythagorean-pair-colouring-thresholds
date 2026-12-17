/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PythagoreanPairColouringThresholds.PairCoreReduction
public import PythagoreanPairColouringThresholds.Pair154.Pair154Graph

public section
set_option autoImplicit false

namespace PythagoreanPairColouringThresholds

/-- The checked refutation applies to the same 154 vertices as the frozen core. -/
theorem pair_core_four : ¬ Colourable pairEdge pairCore 4 :=
  pair_core_of_refutation (vertices := Pair154Certificate.vertices) rfl
    Pair154Certificate.impossibleColouring

/-- The pair graph has a four-colouring through 509 and none at 510. -/
theorem pair_four : Threshold pairEdge 4 510 :=
  pair_four_of_core pair_core_four

end PythagoreanPairColouringThresholds
