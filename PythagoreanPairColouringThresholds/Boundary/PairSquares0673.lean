/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Boundary.PairMask
public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace PairMask
theorem PairSquares0673 : BoundaryMask.Covers squareMember 673 705 :=
  BoundaryMask.covers_of_check (by decide +kernel)
end PairMask
