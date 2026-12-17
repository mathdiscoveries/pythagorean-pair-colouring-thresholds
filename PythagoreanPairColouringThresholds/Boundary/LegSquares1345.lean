/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Boundary.LegMask
public section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace LegMask
theorem LegSquares1345 : BoundaryMask.Covers squareMember 1345 1377 :=
  BoundaryMask.covers_of_check (by decide +kernel)
end LegMask
