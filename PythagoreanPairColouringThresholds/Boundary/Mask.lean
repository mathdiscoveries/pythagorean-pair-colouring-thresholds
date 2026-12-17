/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Init
@[expose] public section
set_option autoImplicit false
namespace BoundaryMask

def contains (bank : Nat → Nat) (n : Nat) : Bool :=
  (bank (n % 64)).testBit (n / 64)

def disjointAt (a : Nat) (target source : Nat → Nat) (r : Nat) : Bool :=
  (((target ((a+r)%64) >>> ((a+r)/64)) &&& source r) == 0)

theorem excludes {a n : Nat} {target source : Nat → Nat}
    (ok : disjointAt a target source (n%64) = true)
    (member : contains source n = true) : contains target (a+n) = false := by
  have zero := beq_iff_eq.mp ok
  have bits := congrArg (fun v : Nat => v.testBit (n/64)) zero
  change (source (n%64)).testBit (n/64) = true at member
  have rem : (a+n)%64 = (a+n%64)%64 := by omega
  have quot : (a+n)/64 = (a+n%64)/64 + n/64 := by omega
  change (((target ((a+n%64)%64) >>> ((a+n%64)/64)) &&& source (n%64)).testBit (n/64)) = (0 : Nat).testBit (n/64) at bits
  rw [Nat.testBit_and, Nat.testBit_shiftRight, member] at bits
  unfold contains
  rw [rem, quot]
  simpa using bits

def allBefore (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && allBefore p n

theorem allBefore_sound {p : Nat → Bool} {n i : Nat} (ok : allBefore p n = true)
    (lt : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n prev =>
    change (p n && allBefore p n) = true at ok
    rw [Bool.and_eq_true] at ok
    have h := ok
    by_cases eq : i = n
    · simpa [eq] using h.1
    · exact prev h.2 (by omega)

def separated (a : Nat) (target source : Nat → Nat) : Bool :=
  allBefore (disjointAt a target source) 64

theorem separated_excludes {a n : Nat} {target source : Nat → Nat}
    (ok : separated a target source = true) (member : contains source n = true) :
    contains target (a+n) = false :=
  excludes (allBefore_sound ok (Nat.mod_lt n (by decide))) member

def Covers (p : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → p i = true

theorem covers_of_check {p : Nat → Bool} {lo hi : Nat}
    (ok : allBefore (fun j => p (lo+j)) (hi-lo) = true) : Covers p lo hi := by
  intro i lower upper
  have cell := allBefore_sound ok (i := i-lo) (by omega)
  simpa [Nat.add_sub_of_le lower] using cell

theorem join {p : Nat → Bool} {a b c : Nat} (left : Covers p a b)
    (right : Covers p b c) : Covers p a c := by
  intro i lo hi
  by_cases cut : i < b
  · exact left i lo cut
  · exact right i (by omega) hi

end BoundaryMask
