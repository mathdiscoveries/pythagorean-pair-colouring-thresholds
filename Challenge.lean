/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Prod

@[expose] public section
set_option autoImplicit false

namespace PythagoreanPairColouringThresholds

/-- Every positive integer point of the page, including its upper endpoint. -/
def page (n : ℕ) : Finset ℕ := Finset.Icc 1 n

def square (n : ℕ) : Bool := decide (n.sqrt ^ 2 = n)

def legEdge (x y : ℕ) : Bool :=
  decide (0 < x ∧ 0 < y ∧ x ≠ y) && square (x ^ 2 + y ^ 2)

/-- The larger of x and y can also be the hypotenuse. The third side is unrestricted. -/
def pairEdge (x y : ℕ) : Bool :=
  decide (0 < x ∧ 0 < y ∧ x ≠ y) &&
    (square (x ^ 2 + y ^ 2) || square ((max x y) ^ 2 - (min x y) ^ 2))

def Colourable (edge : ℕ → ℕ → Bool) (vertices : Finset ℕ) (k : ℕ) : Prop :=
  ∃ colour : {x // x ∈ vertices} → Fin k,
    ∀ x y, edge x.val y.val = true → colour x ≠ colour y

/-- Every smaller page admits a colouring, whereas the indicated page has none. -/
def Threshold (edge : ℕ → ℕ → Bool) (k n : ℕ) : Prop :=
  (∀ m < n, Colourable edge (page m) k) ∧ ¬ Colourable edge (page n) k

def edgeCount (edge : ℕ → ℕ → Bool) (vertices : Finset ℕ) : ℕ :=
  ((vertices.product vertices).filter (fun xy => xy.1 < xy.2 ∧ edge xy.1 xy.2 = true)).card

def obstruction : Finset ℕ := {16, 20, 25, 36, 48, 60, 63, 65, 80, 84, 105}

def legStep (x y h : ℕ) : Prop := legEdge x y = true ∧ x ^ 2 + y ^ 2 = h ^ 2

def pairCore : Finset ℕ :=
  [32, 33, 35, 36, 39, 40, 42, 44, 45, 48, 50, 51, 52, 55, 56, 60, 63, 64, 65, 70, 72, 75,
   77, 78, 80, 84, 85, 87, 88, 90, 91, 96, 99, 100, 102, 104, 105, 108, 112, 116, 117, 119,
   120, 125, 126, 128, 130, 132, 135, 136, 140, 144, 145, 150, 153, 156, 160, 165, 168, 169,
   170, 175, 176, 180, 185, 187, 189, 192, 195, 198, 200, 204, 205, 208, 210, 216, 220, 221,
   224, 225, 231, 232, 234, 240, 250, 252, 255, 260, 261, 264, 265, 270, 272, 273, 275, 280,
   288, 290, 297, 300, 305, 306, 308, 312, 315, 319, 320, 325, 330, 336, 340, 348, 350, 351,
   352, 357, 360, 364, 365, 370, 375, 377, 378, 384, 385, 390, 396, 400, 408, 410, 416, 420,
   425, 429, 432, 435, 440, 442, 444, 445, 450, 455, 468, 476, 480, 481, 485, 493, 495, 500,
   504, 505, 507, 510].toFinset

def legCore : Finset ℕ :=
  [95, 104, 108, 120, 140, 144, 153, 160, 165, 168, 171, 176, 180, 189, 192, 195, 198, 204,
   216, 225, 228, 231, 240, 252, 260, 264, 270, 273, 280, 288, 300, 308, 315, 320, 330, 336,
   350, 352, 360, 384, 385, 396, 405, 420, 429, 432, 440, 448, 450, 455, 462, 468, 480, 495,
   504, 520, 528, 532, 540, 560, 567, 576, 594, 595, 600, 624, 630, 640, 660, 672, 693, 700,
   702, 704, 720, 728, 756, 768, 770, 792, 800, 825, 840, 855, 880, 896, 900, 910, 924, 936,
   945, 960, 975, 1001, 1008, 1050, 1056, 1071, 1080].toFinset

theorem pair_two : Threshold pairEdge 2 5 := by sorry

theorem pair_three : Threshold pairEdge 3 105 := by sorry

theorem pair_four : Threshold pairEdge 4 510 := by sorry

theorem leg_two : Threshold legEdge 2 40 := by sorry

theorem leg_three : Threshold legEdge 3 1080 := by sorry

theorem obstruction_critical :
    edgeCount pairEdge obstruction = 20 ∧ ¬ Colourable pairEdge obstruction 3 ∧
    ∀ v ∈ obstruction, Colourable pairEdge (obstruction.erase v) 3 := by sorry

theorem leg_five_cycle :
    [9, 12, 16, 30, 40].Nodup ∧ (∀ v ∈ [9, 12, 16, 30, 40], v ∈ page 40) ∧
    legStep 9 12 15 ∧ legStep 12 16 20 ∧ legStep 16 30 34 ∧
    legStep 30 40 50 ∧ legStep 40 9 41 := by sorry

theorem pair_core_four : ¬ Colourable pairEdge pairCore 4 := by sorry

theorem leg_core_three : ¬ Colourable legEdge legCore 3 := by sorry

theorem pair_one : Threshold pairEdge 1 4 := by sorry

theorem leg_one : Threshold legEdge 1 4 := by sorry

theorem leg_four_up_to_10000 : ∀ m ≤ 10000, Colourable legEdge (page m) 4 := by sorry

theorem legEdge_div_four_or (x y : ℕ) (h : legEdge x y = true) :
    4 ∣ x ∨ 4 ∣ y := by sorry

theorem leg_colourable_lift_four (k M : ℕ) (h : Colourable legEdge (page M) k) :
    Colourable legEdge (page (4 * M + 3)) (k + 1) := by sorry

theorem colourable_page_mono (edge : ℕ → ℕ → Bool) (k m n : ℕ)
    (h : Colourable edge (page n) k) (hmn : m ≤ n) :
    Colourable edge (page m) k := by sorry

theorem threshold_succ_iff (edge : ℕ → ℕ → Bool) (k n : ℕ) :
    Threshold edge k (n + 1) ↔
      Colourable edge (page n) k ∧ ¬ Colourable edge (page (n + 1)) k := by sorry

theorem leg_threshold_scaling_four (k a b : ℕ)
    (ha : Threshold legEdge k a) (hb : Threshold legEdge (k + 1) b) :
    4 * a ≤ b := by sorry

end PythagoreanPairColouringThresholds
