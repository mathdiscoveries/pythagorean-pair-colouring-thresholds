/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.LegFour.Mask

public section
set_option autoImplicit false
set_option maxRecDepth 8192

namespace LegFour

theorem rows1203 : BoundaryMask.Covers row 1203 5001 :=
  BoundaryMask.covers_of_check (by decide +kernel)

end LegFour
