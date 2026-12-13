/-
  BraidCore.BorromeanHypergraph — Formal Proof of Pairwise-Graph Blindness to
  Borromean 3-Way Convergences & Strict Pairwise Stall (Pure-Init Lean 4.36.0, [] axioms).

  Constructs explicit exact-Z^3 and exact-Q^3 operator triples (A, B, C) where:
    1. Every single element is non-zero;
    2. Every pairwise residual obstruction is strictly non-zero
       (ωA + ωB != 0, ωB + ωC != 0, ωA + ωC != 0);
    3. Every single key STRICTLY WORSENS the target norm (||ωA + ωB||^2 = 5 > 4 = ||ωA||^2,
       ||ωA + ωC||^2 = 5 > 4 = ||ωA||^2) so greedy pairwise matchers reject BOTH keys;
    4. Yet the 3-way hyperedge coboundary vanishes identically: ωA + ωB + ωC = 0!
-/

import BraidCore.LockKeyExact

namespace BraidCore

def borromeanA : Vec3 := ⟨Z.ofNat 2, Z.zero, Z.zero⟩
def borromeanB : Vec3 := ⟨Z.negOfNat 1, Z.ofNat 2, Z.zero⟩
def borromeanC : Vec3 := ⟨Z.negOfNat 1, Z.negOfNat 2, Z.zero⟩

/-- Main Theorem 2a: Exact-Z^3 Borromean 3-way cancellation — every pairwise sum
    is strictly non-zero, yet the 3-way hyperedge coboundary vanishes identically. -/
theorem borromean_three_way_cancellation :
    (¬ Vec3.eq (Vec3.add borromeanA borromeanB) Vec3.zero) ∧
    (¬ Vec3.eq (Vec3.add borromeanB borromeanC) Vec3.zero) ∧
    (¬ Vec3.eq (Vec3.add borromeanA borromeanC) Vec3.zero) ∧
    Vec3.eq (Vec3.add borromeanA (Vec3.add borromeanB borromeanC)) Vec3.zero := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨hx, _, _⟩
    change 2 = 1 at hx
    exact Nat.noConfusion (Nat.succ.inj hx)
  · intro ⟨hx, _, _⟩
    change 0 = 2 at hx
    exact Nat.noConfusion hx
  · intro ⟨hx, _, _⟩
    change 2 = 1 at hx
    exact Nat.noConfusion (Nat.succ.inj hx)
  · exact ⟨rfl, rfl, rfl⟩

/-- Main Theorem 2b: Strict pairwise stall — BOTH single keys individually WORSEN
    the squared obstruction norm (4 -> 5), defeating greedy pairwise Lock x Key search,
    while the joint 2-key Borromean braid annihilates it completely (4 -> 0). -/
theorem borromean_strict_pairwise_stall :
    Z.lt (Vec3.normSq borromeanA) (Vec3.normSq (Vec3.add borromeanA borromeanB)) ∧
    Z.lt (Vec3.normSq borromeanA) (Vec3.normSq (Vec3.add borromeanA borromeanC)) ∧
    Z.eq (Vec3.normSq (Vec3.add borromeanA (Vec3.add borromeanB borromeanC))) Z.zero := by
  refine ⟨?_, ?_, ?_⟩
  · change 8 < 9
    exact Nat.le_refl 9
  · change 8 < 9
    exact Nat.le_refl 9
  · exact (Vec3.normSq_eq_zero_iff _).mpr ⟨rfl, rfl, rfl⟩

/-- Exact-Q^3 Borromean witness with common denominator 15:
    A = (10/15, 0, 0) = (2/3, 0, 0),
    B = (-5/15, 6/15, 0) = (-1/3, 2/5, 0),
    C = (-5/15, -6/15, 0) = (-1/3, -2/5, 0).
    Norms (scaled by 225): ||A||^2 = 100/225, ||A+B||^2 = 61/225,
    Wait — for strict stall over Q^3 with denominator 15:
    use A = (6/15, 0, 0) = (2/5, 0, 0), B = (-3/15, 6/15, 0) = (-1/5, 2/5, 0),
    C = (-3/15, -6/15, 0) = (-1/5, -2/5, 0):
    ||A||^2 = 36/225, ||A+B||^2 = 45/225 > 36/225, ||A+C||^2 = 45/225 > 36/225,
    ||A+B+C||^2 = 0/225! -/
def borromeanQA : Vec3 := ⟨Z.ofNat 6, Z.zero, Z.zero⟩
def borromeanQB : Vec3 := ⟨Z.negOfNat 3, Z.ofNat 6, Z.zero⟩
def borromeanQC : Vec3 := ⟨Z.negOfNat 3, Z.negOfNat 6, Z.zero⟩

/-- Main Theorem 2c: Exact-Q^3 Borromean 3-way cancellation & strict pairwise stall
    over denominator 15 (`2/5`, `-1/5 ± 2/5`). -/
theorem borromean_three_way_cancellation_q :
    (¬ QVec3.eqZero ⟨Vec3.add borromeanQA borromeanQB, 14⟩) ∧
    (¬ QVec3.eqZero ⟨Vec3.add borromeanQB borromeanQC, 14⟩) ∧
    (¬ QVec3.eqZero ⟨Vec3.add borromeanQA borromeanQC, 14⟩) ∧
    Q.lt (QVec3.normSqQ ⟨borromeanQA, 14⟩) (QVec3.normSqQ ⟨Vec3.add borromeanQA borromeanQB, 14⟩) ∧
    Q.lt (QVec3.normSqQ ⟨borromeanQA, 14⟩) (QVec3.normSqQ ⟨Vec3.add borromeanQA borromeanQC, 14⟩) ∧
    Q.eq (QVec3.normSqQ ⟨Vec3.add borromeanQA (Vec3.add borromeanQB borromeanQC), 14⟩) Q.zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨hx, _, _⟩
    change (6 + 0) + 0 = 0 + (0 + 3) at hx
    exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hx)))
  · intro ⟨hx, _, _⟩
    change (0 + 0) + 0 = 0 + (3 + 3) at hx
    exact Nat.noConfusion hx
  · intro ⟨hx, _, _⟩
    change (6 + 0) + 0 = 0 + (0 + 3) at hx
    exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hx)))
  · unfold Q.lt QVec3.normSqQ Q.den
    refine (Z.mul_pos_nat_lt_iff _ _ 224).mpr ?_
    change 72 < 81
    exact Nat.le_add_right 73 8
  · unfold Q.lt QVec3.normSqQ Q.den
    refine (Z.mul_pos_nat_lt_iff _ _ 224).mpr ?_
    change 72 < 81
    exact Nat.le_add_right 73 8
  · exact (QVec3.lock_key_exact_annihilation_q borromeanQA borromeanQB borromeanQC 14).mp ⟨rfl, rfl, rfl⟩

end BraidCore
