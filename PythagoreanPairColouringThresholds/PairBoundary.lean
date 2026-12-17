/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PythagoreanPairColouringThresholds.Colourings

public section
set_option autoImplicit false

namespace PythagoreanPairColouringThresholds

/-- Indexed by the actual vertex label, with an unused colour at zero. -/
private def boundaryColours : Array (Fin 3) := #[
  0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 2, 2, 2, 0, 1, 1, 1,
  2, 1, 0, 0, 2, 0, 0, 0, 2, 1, 1, 1, 1, 2, 0, 2,
  2, 0, 0, 0, 1, 0, 2, 1, 2, 0, 0, 0, 2, 0, 0, 2,
  0, 0, 1, 1, 0, 2, 1, 1, 2, 2, 0, 1, 0, 0, 2, 1,
  0, 1, 0, 0, 1, 2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0,
  0, 2, 0, 1, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0,
  2, 0, 2, 2, 1, 1, 0, 2]

private def pairColour (x : ℕ) : Fin 3 := boundaryColours[x]?.getD 0

theorem pair_below_105 : Colourable pairEdge (page 104) 3 :=
  colourable_of_table pairColour (by decide +kernel)

end PythagoreanPairColouringThresholds
