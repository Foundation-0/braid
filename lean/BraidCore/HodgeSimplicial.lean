/-
  BraidCore.HodgeSimplicial — Exact Simplicial Boundary (∂₁ ∘ ∂₂ = 0) and
  Hodge 1-Laplacian (L₁ = B₁ᵀ B₁ + B₂ B₂ᵀ) Harmonic Hole Exactness
  (Pure-Init Lean 4.36.0, literal [] axioms).

  Simplicial complex K:
    Vertices (4): v0, v1, v2, v3
    Oriented edges (5):
      e0 = (0 -> 1), e1 = (1 -> 2), e2 = (0 -> 2), e3 = (2 -> 3), e4 = (0 -> 3)
    Filled 2-simplex (triangle) in K_partial:
      t0 = (0, 1, 2) with boundary ∂₂(t0) = e0 + e1 - e2
    Missing 2-simplex (unfilled convergence hole):
      t1 = (0, 2, 3) with boundary ∂₂(t1) = e2 + e3 - e4

  We prove unconditionally:
    1. ∂₁ ∘ ∂₂ = 0 on both K_partial and K_filled (boundary_squared_zero).
    2. zᵀ L₁ z = ||B₁ z||² + ||B₂ᵀ z||² >= 0 for ALL z in Z^5.
    3. z ∈ ker(L₁) ↔ (B₁ z = 0 ∧ B₂ᵀ z = 0) (harmonic 1-cycles = unfilled loops!).
    4. zHole = (1, 1, 2, 3, -3) is a non-zero harmonic 1-cycle of K_partial (||zHole||² = 24 > 0,
       zHoleᵀ L₁ zHole = 0).
    5. Filling the missing convergence t1 = (0, 2, 3) raises zHoleᵀ L₁_filled zHole to 64 > 0
       and kills the entire harmonic kernel: ker(L₁_filled) = {0} (Betti_1: 1 -> 0).
-/

import BraidCore.ExactArith

namespace BraidCore

structure Vec4 where
  v0 : Z
  v1 : Z
  v2 : Z
  v3 : Z
  deriving DecidableEq, Repr

structure Vec5 where
  e0 : Z
  e1 : Z
  e2 : Z
  e3 : Z
  e4 : Z
  deriving DecidableEq, Repr

namespace Hodge

def vec4Zero : Vec4 := ⟨Z.zero, Z.zero, Z.zero, Z.zero⟩
def vec5Zero : Vec5 := ⟨Z.zero, Z.zero, Z.zero, Z.zero, Z.zero⟩

def vec4Eq (a b : Vec4) : Prop :=
  Z.eq a.v0 b.v0 ∧ Z.eq a.v1 b.v1 ∧ Z.eq a.v2 b.v2 ∧ Z.eq a.v3 b.v3

def vec5Eq (a b : Vec5) : Prop :=
  Z.eq a.e0 b.e0 ∧ Z.eq a.e1 b.e1 ∧ Z.eq a.e2 b.e2 ∧ Z.eq a.e3 b.e3 ∧ Z.eq a.e4 b.e4

def normSq4 (v : Vec4) : Z :=
  Z.add (Z.add (Z.sq v.v0) (Z.sq v.v1)) (Z.add (Z.sq v.v2) (Z.sq v.v3))

def normSq5 (z : Vec5) : Z :=
  Z.add (Z.sq z.e0) (Z.add (Z.sq z.e1) (Z.add (Z.sq z.e2) (Z.add (Z.sq z.e3) (Z.sq z.e4))))

def dot4 (a b : Vec4) : Z :=
  Z.add (Z.add (Z.mul a.v0 b.v0) (Z.mul a.v1 b.v1))
        (Z.add (Z.mul a.v2 b.v2) (Z.mul a.v3 b.v3))

def dot5 (a b : Vec5) : Z :=
  Z.add (Z.mul a.e0 b.e0)
    (Z.add (Z.mul a.e1 b.e1)
      (Z.add (Z.mul a.e2 b.e2)
        (Z.add (Z.mul a.e3 b.e3) (Z.mul a.e4 b.e4))))

def add5 (a b : Vec5) : Vec5 :=
  ⟨Z.add a.e0 b.e0, Z.add a.e1 b.e1, Z.add a.e2 b.e2, Z.add a.e3 b.e3, Z.add a.e4 b.e4⟩

/-- Boundary operator `B1 : C_1 -> C_0` (`∂₁` mapping 5 oriented edges to 4 vertices).
    e0=(0->1), e1=(1->2), e2=(0->2), e3=(2->3), e4=(0->3).
    (B1 z)_0 = -e0 - e2 - e4
    (B1 z)_1 =  e0 - e1
    (B1 z)_2 =  e1 + e2 - e3
    (B1 z)_3 =  e3 + e4 -/
def B1 (z : Vec5) : Vec4 :=
  ⟨Z.neg (Z.add z.e0 (Z.add z.e2 z.e4)),
   Z.sub z.e0 z.e1,
   Z.sub (Z.add z.e1 z.e2) z.e3,
   Z.add z.e3 z.e4⟩

/-- Coboundary adjoint `B1^T : C_0 -> C_1` (`d_0`). -/
def B1T (u : Vec4) : Vec5 :=
  ⟨Z.sub u.v1 u.v0,
   Z.sub u.v2 u.v1,
   Z.sub u.v2 u.v0,
   Z.sub u.v3 u.v2,
   Z.sub u.v3 u.v0⟩

/-- Boundary operator `B2 : C_2 -> C_1` for `K_partial` (single filled triangle `t0 = (0,1,2)`). -/
def B2Partial (t0 : Z) : Vec5 :=
  ⟨t0, t0, Z.neg t0, Z.zero, Z.zero⟩

/-- Coboundary `B2^T : C_1 -> C_2` for `K_partial`. -/
def B2TPartial (z : Vec5) : Z :=
  Z.sub (Z.add z.e0 z.e1) z.e2

/-- Boundary operator `B2_filled : C_2 -> C_1` with both `t0=(0,1,2)` and `t1=(0,2,3)`. -/
def B2Filled (t0 t1 : Z) : Vec5 :=
  ⟨t0, t0, Z.sub t1 t0, t1, Z.neg t1⟩

/-- Second face coboundary `(B2^T z)_1` for triangle `t1 = (0,2,3)`. -/
def B2TFace1 (z : Vec5) : Z :=
  Z.sub (Z.add z.e2 z.e3) z.e4

/-- Hodge 1-Laplacian `L1 = B1^T B1 + B2 B2^T` on `K_partial`. -/
def L1Partial (z : Vec5) : Vec5 :=
  add5 (B1T (B1 z)) (B2Partial (B2TPartial z))

/-- Hodge 1-Laplacian `L1_filled` on `K_filled` (with both triangles filled). -/
def L1Filled (z : Vec5) : Vec5 :=
  add5 (B1T (B1 z)) (B2Filled (B2TPartial z) (B2TFace1 z))

private theorem z_mul_neg_right (a b : Z) : Z.eq (Z.mul a (Z.neg b)) (Z.neg (Z.mul a b)) := by
  unfold Z.eq Z.mul Z.neg
  rw [Nat.add_comm (a.p * b.n) (a.n * b.p), Nat.add_comm (a.p * b.p) (a.n * b.n)]

private theorem z_mul_neg_left (a b : Z) : Z.eq (Z.mul (Z.neg a) b) (Z.neg (Z.mul a b)) :=
  Z.eq_trans (Z.mul_comm (Z.neg a) b)
    (Z.eq_trans (z_mul_neg_right b a) (Z.eq_neg (Z.mul_comm b a)))

private theorem z_neg_add (a b : Z) : Z.eq (Z.neg (Z.add a b)) (Z.add (Z.neg a) (Z.neg b)) := by
  unfold Z.eq Z.neg Z.add
  rfl

private theorem z_neg_neg (a : Z) : Z.eq (Z.neg (Z.neg a)) a := rfl

private theorem z_sub_self (a : Z) : Z.eq (Z.sub a a) Z.zero := Z.add_neg_cancel a

private theorem z_mul_sub (a b c : Z) : Z.eq (Z.mul a (Z.sub b c)) (Z.sub (Z.mul a b) (Z.mul a c)) :=
  Z.eq_trans (Z.mul_add a b (Z.neg c)) (Z.eq_add (Z.eq_refl _) (z_mul_neg_right a c))

private theorem z_sub_mul (a b c : Z) : Z.eq (Z.mul (Z.sub a b) c) (Z.sub (Z.mul a c) (Z.mul b c)) :=
  Z.eq_trans (Z.add_mul a (Z.neg b) c) (Z.eq_add (Z.eq_refl _) (z_mul_neg_left b c))

private theorem z_add_zero_right_eq {a b : Z} (h : Z.eq b Z.zero) : Z.eq (Z.add a b) a :=
  Z.eq_trans (Z.eq_add (Z.eq_refl a) h) (Z.add_zero a)

/-- Main Theorem 4a: Exact Simplicial Boundary Identity `∂₁ ∘ ∂₂ = 0` on `K_partial`. -/
theorem boundary_squared_zero_partial (t0 : Z) :
    vec4Eq (B1 (B2Partial t0)) vec4Zero := by
  unfold vec4Eq B1 B2Partial vec4Zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- -(t0 + (-t0 + 0)) = 0
    have h1 : Z.eq (Z.add (Z.neg t0) Z.zero) (Z.neg t0) := Z.add_zero (Z.neg t0)
    have h2 : Z.eq (Z.add t0 (Z.add (Z.neg t0) Z.zero)) Z.zero :=
      Z.eq_trans (Z.eq_add (Z.eq_refl t0) h1) (Z.add_neg_cancel t0)
    exact Z.eq_neg h2
  · exact Z.add_neg_cancel t0
  · -- (t0 + -t0) - 0 = 0
    have h1 := Z.add_neg_cancel t0
    exact Z.eq_trans (Z.eq_sub h1 (Z.eq_refl Z.zero)) rfl
  · exact rfl

/-- Main Theorem 4b: Exact Simplicial Boundary Identity `∂₁ ∘ ∂₂ = 0` on `K_filled`
    for arbitrary weights `(t0, t1)` on both oriented 2-simplices. -/
theorem boundary_squared_zero (t0 t1 : Z) :
    vec4Eq (B1 (B2Filled t0 t1)) vec4Zero := by
  unfold vec4Eq B1 B2Filled vec4Zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- v0: -(t0 + ((t1 - t0) + -t1)) = 0
    change (t0.n + ((t1.n + t0.p) + t1.p)) + 0 = 0 + (t0.p + ((t1.p + t0.n) + t1.n))
    rw [Nat.add_zero, Nat.zero_add]
    have h1 : t0.n + ((t1.n + t0.p) + t1.p) = (t0.p + t0.n) + (t1.p + t1.n) := by
      rw [Nat.add_assoc t1.n t0.p t1.p, Nat.add_comm t0.p t1.p, ← Nat.add_assoc t1.n t1.p t0.p,
          Nat.add_comm (t1.n + t1.p) t0.p, ← Nat.add_assoc t0.n t0.p (t1.n + t1.p),
          Nat.add_comm t0.n t0.p, Nat.add_comm t1.n t1.p]
    have h2 : t0.p + ((t1.p + t0.n) + t1.n) = (t0.p + t0.n) + (t1.p + t1.n) := by
      rw [Nat.add_assoc t1.p t0.n t1.n, Nat.add_comm t0.n t1.n, ← Nat.add_assoc t1.p t1.n t0.n,
          Nat.add_comm (t1.p + t1.n) t0.n, ← Nat.add_assoc t0.p t0.n (t1.p + t1.n)]
    rw [h1, h2]
  · exact Z.add_neg_cancel t0
  · -- v2: (t0 + (t1 - t0)) - t1 = 0
    change ((t0.p + (t1.p + t0.n)) + t1.n) + 0 = 0 + ((t0.n + (t1.n + t0.p)) + t1.p)
    rw [Nat.add_zero, Nat.zero_add]
    have h1 : (t0.p + (t1.p + t0.n)) + t1.n = (t0.p + t0.n) + (t1.p + t1.n) := by
      rw [Nat.add_comm t1.p t0.n, ← Nat.add_assoc t0.p t0.n t1.p, Nat.add_assoc]
    have h2 : (t0.n + (t1.n + t0.p)) + t1.p = (t0.p + t0.n) + (t1.p + t1.n) := by
      rw [Nat.add_comm t1.n t0.p, ← Nat.add_assoc t0.n t0.p t1.n,
          Nat.add_comm t0.n t0.p, Nat.add_assoc, Nat.add_comm t1.n t1.p]
    rw [h1, h2]
  · exact Z.add_neg_cancel t1

/-- Adjoint identity `⟨z, B1^T u⟩_5 = ⟨B1 z, u⟩_4` over all `z : Vec5`, `u : Vec4`. -/
theorem B1_adjoint (z : Vec5) (u : Vec4) :
    Z.eq (dot5 z (B1T u)) (dot4 (B1 z) u) := by
  -- Expand both sides directly into sums of z_i * u_j terms over Z.eq
  have he0 := z_mul_sub z.e0 u.v1 u.v0
  have he1 := z_mul_sub z.e1 u.v2 u.v1
  have he2 := z_mul_sub z.e2 u.v2 u.v0
  have he3 := z_mul_sub z.e3 u.v3 u.v2
  have he4 := z_mul_sub z.e4 u.v3 u.v0
  have hlhs : Z.eq (dot5 z (B1T u))
      (Z.add (Z.sub (Z.mul z.e0 u.v1) (Z.mul z.e0 u.v0))
        (Z.add (Z.sub (Z.mul z.e1 u.v2) (Z.mul z.e1 u.v1))
          (Z.add (Z.sub (Z.mul z.e2 u.v2) (Z.mul z.e2 u.v0))
            (Z.add (Z.sub (Z.mul z.e3 u.v3) (Z.mul z.e3 u.v2))
                   (Z.sub (Z.mul z.e4 u.v3) (Z.mul z.e4 u.v0)))))) :=
    Z.eq_add he0 (Z.eq_add he1 (Z.eq_add he2 (Z.eq_add he3 he4)))
  -- Expand RHS:
  have hv0 : Z.eq (Z.mul (Z.neg (Z.add z.e0 (Z.add z.e2 z.e4))) u.v0)
      (Z.add (Z.neg (Z.mul z.e0 u.v0))
             (Z.add (Z.neg (Z.mul z.e2 u.v0)) (Z.neg (Z.mul z.e4 u.v0)))) := by
    have h1 := z_mul_neg_left (Z.add z.e0 (Z.add z.e2 z.e4)) u.v0
    have h2 := Z.eq_neg (Z.eq_trans (Z.add_mul z.e0 (Z.add z.e2 z.e4) u.v0)
                          (Z.eq_add (Z.eq_refl _) (Z.add_mul z.e2 z.e4 u.v0)))
    have h3 := Z.eq_trans (z_neg_add (Z.mul z.e0 u.v0) (Z.add (Z.mul z.e2 u.v0) (Z.mul z.e4 u.v0)))
                 (Z.eq_add (Z.eq_refl _) (z_neg_add (Z.mul z.e2 u.v0) (Z.mul z.e4 u.v0)))
    exact Z.eq_trans h1 (Z.eq_trans h2 h3)
  have hv1 := z_sub_mul z.e0 z.e1 u.v1
  have hv2 := Z.eq_trans (z_sub_mul (Z.add z.e1 z.e2) z.e3 u.v2)
                (Z.eq_add (Z.add_mul z.e1 z.e2 u.v2) (Z.eq_refl _))
  have hv3 := Z.add_mul z.e3 z.e4 u.v3
  have hrhs : Z.eq (dot4 (B1 z) u)
      (Z.add (Z.add (Z.add (Z.neg (Z.mul z.e0 u.v0))
                           (Z.add (Z.neg (Z.mul z.e2 u.v0)) (Z.neg (Z.mul z.e4 u.v0))))
                    (Z.sub (Z.mul z.e0 u.v1) (Z.mul z.e1 u.v1)))
             (Z.add (Z.sub (Z.add (Z.mul z.e1 u.v2) (Z.mul z.e2 u.v2)) (Z.mul z.e3 u.v2))
                    (Z.add (Z.mul z.e3 u.v3) (Z.mul z.e4 u.v3)))) :=
    Z.eq_add (Z.eq_add hv0 hv1) (Z.eq_add hv2 hv3)
  -- Now compare the two 10-term sums by pure commutativity/associativity on Z.p and Z.n!
  refine Z.eq_trans hlhs (Z.eq_trans ?_ (Z.eq_symm hrhs))
  -- Both sides are sums of the exact same 10 Z terms:
  -- t0 = z0*u1, t1 = -(z0*u0), t2 = z1*u2, t3 = -(z1*u1), t4 = z2*u2,
  -- t5 = -(z2*u0), t6 = z3*u3, t7 = -(z3*u2), t8 = z4*u3, t9 = -(z4*u0)
  let t0 := Z.mul z.e0 u.v1
  let t1 := Z.neg (Z.mul z.e0 u.v0)
  let t2 := Z.mul z.e1 u.v2
  let t3 := Z.neg (Z.mul z.e1 u.v1)
  let t4 := Z.mul z.e2 u.v2
  let t5 := Z.neg (Z.mul z.e2 u.v0)
  let t6 := Z.mul z.e3 u.v3
  let t7 := Z.neg (Z.mul z.e3 u.v2)
  let t8 := Z.mul z.e4 u.v3
  let t9 := Z.neg (Z.mul z.e4 u.v0)
  change Z.eq
    (Z.add (Z.add t0 t1) (Z.add (Z.add t2 t3) (Z.add (Z.add t4 t5) (Z.add (Z.add t6 t7) (Z.add t8 t9)))))
    (Z.add (Z.add (Z.add t1 (Z.add t5 t9)) (Z.add t0 t3))
           (Z.add (Z.add (Z.add t2 t4) t7) (Z.add t6 t8)))
  -- Group LHS into the exact 4 blocks of RHS:
  -- Block A = t1 + (t5 + t9), Block B = t0 + t3, Block C = (t2 + t4) + t7, Block D = t6 + t8
  have h6789 : Z.eq (Z.add (Z.add t6 t7) (Z.add t8 t9)) (Z.add (Z.add t7 t9) (Z.add t6 t8)) := by
    exact Z.eq_trans (Z.add4_swap t6 t7 t8 t9) (Z.add_comm (Z.add t6 t8) (Z.add t7 t9))
  have h45_6789 : Z.eq (Z.add (Z.add t4 t5) (Z.add (Z.add t6 t7) (Z.add t8 t9)))
                       (Z.add (Z.add t5 t9) (Z.add (Z.add t4 t7) (Z.add t6 t8))) := by
    have s1 := Z.eq_add (Z.eq_refl (Z.add t4 t5)) h6789
    have s2 := Z.eq_symm (Z.add_assoc (Z.add t4 t5) (Z.add t7 t9) (Z.add t6 t8))
    have s3 := Z.eq_trans (Z.add4_swap t4 t5 t7 t9) (Z.add_comm (Z.add t4 t7) (Z.add t5 t9))
    have s4 := Z.eq_add s3 (Z.eq_refl (Z.add t6 t8))
    have s5 := Z.add_assoc (Z.add t5 t9) (Z.add t4 t7) (Z.add t6 t8)
    exact Z.eq_trans s1 (Z.eq_trans s2 (Z.eq_trans s4 s5))
  have h23_rest : Z.eq (Z.add (Z.add t2 t3) (Z.add (Z.add t4 t5) (Z.add (Z.add t6 t7) (Z.add t8 t9))))
                       (Z.add (Z.add t3 (Z.add t5 t9)) (Z.add (Z.add (Z.add t2 t4) t7) (Z.add t6 t8))) := by
    have s1 := Z.eq_add (Z.eq_refl (Z.add t2 t3)) h45_6789
    have s2 := Z.eq_symm (Z.add_assoc (Z.add t2 t3) (Z.add t5 t9) (Z.add (Z.add t4 t7) (Z.add t6 t8)))
    have s3 := Z.eq_trans (Z.add_assoc t2 t3 (Z.add t5 t9))
                 (Z.add_comm t2 (Z.add t3 (Z.add t5 t9)))
    have s4 := Z.eq_add s3 (Z.eq_refl (Z.add (Z.add t4 t7) (Z.add t6 t8)))
    have s5 := Z.add_assoc (Z.add t3 (Z.add t5 t9)) t2 (Z.add (Z.add t4 t7) (Z.add t6 t8))
    have s6 := Z.eq_symm (Z.add_assoc t2 (Z.add t4 t7) (Z.add t6 t8))
    have s7 := Z.eq_symm (Z.add_assoc t2 t4 t7)
    have s8 := Z.eq_add (Z.eq_refl (Z.add t3 (Z.add t5 t9)))
                        (Z.eq_trans s6 (Z.eq_add s7 (Z.eq_refl (Z.add t6 t8))))
    exact Z.eq_trans s1 (Z.eq_trans s2 (Z.eq_trans s4 (Z.eq_trans s5 s8)))
  have hfull : Z.eq (Z.add (Z.add t0 t1) (Z.add (Z.add t3 (Z.add t5 t9))
                           (Z.add (Z.add (Z.add t2 t4) t7) (Z.add t6 t8))))
                    (Z.add (Z.add (Z.add t1 (Z.add t5 t9)) (Z.add t0 t3))
                           (Z.add (Z.add (Z.add t2 t4) t7) (Z.add t6 t8))) := by
    have s1 := Z.eq_symm (Z.add_assoc (Z.add t0 t1) (Z.add t3 (Z.add t5 t9))
                                      (Z.add (Z.add (Z.add t2 t4) t7) (Z.add t6 t8)))
    have s2 := Z.eq_trans (Z.add4_swap t0 t1 t3 (Z.add t5 t9))
                 (Z.add_comm (Z.add t0 t3) (Z.add t1 (Z.add t5 t9)))
    exact Z.eq_trans s1 (Z.eq_add s2 (Z.eq_refl _))
  exact Z.eq_trans (Z.eq_add (Z.eq_refl (Z.add t0 t1)) h23_rest) hfull

/-- Adjoint identity `⟨z, B2Partial t⟩_5 = (B2TPartial z) * t`. -/
theorem B2Partial_adjoint (z : Vec5) (t : Z) :
    Z.eq (dot5 z (B2Partial t)) (Z.mul (B2TPartial z) t) := by
  unfold dot5 B2Partial B2TPartial
  have h3 : Z.eq (Z.mul z.e3 Z.zero) Z.zero := by
    change (z.e3.p * 0 + z.e3.n * 0) + 0 = 0 + (z.e3.p * 0 + z.e3.n * 0)
    rfl
  have h4 : Z.eq (Z.mul z.e4 Z.zero) Z.zero := by
    change (z.e4.p * 0 + z.e4.n * 0) + 0 = 0 + (z.e4.p * 0 + z.e4.n * 0)
    rfl
  have h34 : Z.eq (Z.add (Z.mul z.e3 Z.zero) (Z.mul z.e4 Z.zero)) Z.zero :=
    Z.eq_trans (Z.eq_add h3 h4) (Z.add_zero Z.zero)
  have h2 : Z.eq (Z.add (Z.mul z.e2 (Z.neg t)) (Z.add (Z.mul z.e3 Z.zero) (Z.mul z.e4 Z.zero)))
                 (Z.neg (Z.mul z.e2 t)) :=
    Z.eq_trans (Z.eq_add (z_mul_neg_right z.e2 t) h34) (Z.add_zero _)
  have h12 : Z.eq (Z.add (Z.mul z.e0 t) (Z.add (Z.mul z.e1 t)
                         (Z.add (Z.mul z.e2 (Z.neg t))
                                (Z.add (Z.mul z.e3 Z.zero) (Z.mul z.e4 Z.zero)))))
                  (Z.sub (Z.add (Z.mul z.e0 t) (Z.mul z.e1 t)) (Z.mul z.e2 t)) :=
    Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.eq_add (Z.eq_refl _) h2))
      (Z.eq_symm (Z.add_assoc (Z.mul z.e0 t) (Z.mul z.e1 t) (Z.neg (Z.mul z.e2 t))))
  have hr := Z.eq_trans (z_sub_mul (Z.add z.e0 z.e1) z.e2 t)
               (Z.eq_add (Z.add_mul z.e0 z.e1 t) (Z.eq_refl _))
  exact Z.eq_trans h12 (Z.eq_symm hr)

/-- Adjoint identity for `B2Filled`: `⟨z, B2Filled t0 t1⟩_5 = (B2TPartial z)*t0 + (B2TFace1 z)*t1`. -/
theorem B2Filled_adjoint (z : Vec5) (t0 t1 : Z) :
    Z.eq (dot5 z (B2Filled t0 t1))
         (Z.add (Z.mul (B2TPartial z) t0) (Z.mul (B2TFace1 z) t1)) := by
  unfold dot5 B2Filled B2TPartial B2TFace1
  have h2 := z_mul_sub z.e2 t1 t0
  have h4 := z_mul_neg_right z.e4 t1
  have hl : Z.eq (Z.add (Z.mul z.e0 t0)
                   (Z.add (Z.mul z.e1 t0)
                     (Z.add (Z.mul z.e2 (Z.sub t1 t0))
                       (Z.add (Z.mul z.e3 t1) (Z.mul z.e4 (Z.neg t1))))))
                 (Z.add (Z.sub (Z.add (Z.mul z.e0 t0) (Z.mul z.e1 t0)) (Z.mul z.e2 t0))
                        (Z.sub (Z.add (Z.mul z.e2 t1) (Z.mul z.e3 t1)) (Z.mul z.e4 t1))) := by
    have s1 : Z.eq
      (Z.add (Z.mul z.e0 t0)
        (Z.add (Z.mul z.e1 t0)
          (Z.add (Z.mul z.e2 (Z.sub t1 t0))
            (Z.add (Z.mul z.e3 t1) (Z.mul z.e4 (Z.neg t1))))))
      (Z.add (Z.mul z.e0 t0)
        (Z.add (Z.mul z.e1 t0)
          (Z.add (Z.sub (Z.mul z.e2 t1) (Z.mul z.e2 t0))
            (Z.add (Z.mul z.e3 t1) (Z.neg (Z.mul z.e4 t1)))))) :=
      Z.eq_add (Z.eq_refl (Z.mul z.e0 t0))
        (Z.eq_add (Z.eq_refl (Z.mul z.e1 t0))
          (Z.eq_add h2 (Z.eq_add (Z.eq_refl (Z.mul z.e3 t1)) h4)))
    let a0 := Z.mul z.e0 t0
    let a1 := Z.mul z.e1 t0
    let a2 := Z.neg (Z.mul z.e2 t0)
    let b2 := Z.mul z.e2 t1
    let b3 := Z.mul z.e3 t1
    let b4 := Z.neg (Z.mul z.e4 t1)
    refine Z.eq_trans s1 ?_
    change Z.eq (Z.add a0 (Z.add a1 (Z.add (Z.add b2 a2) (Z.add b3 b4))))
                (Z.add (Z.add (Z.add a0 a1) a2) (Z.add (Z.add b2 b3) b4))
    have p1 : Z.eq (Z.add (Z.add b2 a2) (Z.add b3 b4))
                   (Z.add a2 (Z.add (Z.add b2 b3) b4)) := by
      have c1 := Z.eq_add (Z.add_comm b2 a2) (Z.eq_refl (Z.add b3 b4))
      have c2 := Z.add_assoc a2 b2 (Z.add b3 b4)
      have c3 := Z.eq_add (Z.eq_refl a2) (Z.eq_symm (Z.add_assoc b2 b3 b4))
      exact Z.eq_trans c1 (Z.eq_trans c2 c3)
    have p2 := Z.eq_add (Z.eq_refl a0) (Z.eq_add (Z.eq_refl a1) p1)
    have p3 := Z.eq_add (Z.eq_refl a0) (Z.eq_symm (Z.add_assoc a1 a2 (Z.add (Z.add b2 b3) b4)))
    have p4 := Z.eq_symm (Z.add_assoc a0 (Z.add a1 a2) (Z.add (Z.add b2 b3) b4))
    have p5 := Z.eq_add (Z.eq_symm (Z.add_assoc a0 a1 a2)) (Z.eq_refl (Z.add (Z.add b2 b3) b4))
    exact Z.eq_trans p2 (Z.eq_trans p3 (Z.eq_trans p4 p5))
  have hr0 := Z.eq_trans (z_sub_mul (Z.add z.e0 z.e1) z.e2 t0)
                (Z.eq_add (Z.add_mul z.e0 z.e1 t0) (Z.eq_refl _))
  have hr1 := Z.eq_trans (z_sub_mul (Z.add z.e2 z.e3) z.e4 t1)
                (Z.eq_add (Z.add_mul z.e2 z.e3 t1) (Z.eq_refl _))
  exact Z.eq_trans hl (Z.eq_symm (Z.eq_add hr0 hr1))

private theorem dot5_add_right (z a b : Vec5) :
    Z.eq (dot5 z (add5 a b)) (Z.add (dot5 z a) (dot5 z b)) := by
  unfold dot5 add5
  have h0 := Z.mul_add z.e0 a.e0 b.e0
  have h1 := Z.mul_add z.e1 a.e1 b.e1
  have h2 := Z.mul_add z.e2 a.e2 b.e2
  have h3 := Z.mul_add z.e3 a.e3 b.e3
  have h4 := Z.mul_add z.e4 a.e4 b.e4
  have s0 := Z.eq_add h0 (Z.eq_add h1 (Z.eq_add h2 (Z.eq_add h3 h4)))
  have p34 := Z.add4_swap (Z.mul z.e3 a.e3) (Z.mul z.e3 b.e3) (Z.mul z.e4 a.e4) (Z.mul z.e4 b.e4)
  have p234 := Z.eq_trans (Z.eq_add (Z.eq_refl _) p34)
                 (Z.add4_swap (Z.mul z.e2 a.e2) (Z.mul z.e2 b.e2)
                   (Z.add (Z.mul z.e3 a.e3) (Z.mul z.e4 a.e4))
                   (Z.add (Z.mul z.e3 b.e3) (Z.mul z.e4 b.e4)))
  have p1234 := Z.eq_trans (Z.eq_add (Z.eq_refl _) p234)
                 (Z.add4_swap (Z.mul z.e1 a.e1) (Z.mul z.e1 b.e1)
                   (Z.add (Z.mul z.e2 a.e2) (Z.add (Z.mul z.e3 a.e3) (Z.mul z.e4 a.e4)))
                   (Z.add (Z.mul z.e2 b.e2) (Z.add (Z.mul z.e3 b.e3) (Z.mul z.e4 b.e4))))
  have p01234 := Z.eq_trans (Z.eq_add (Z.eq_refl _) p1234)
                 (Z.add4_swap (Z.mul z.e0 a.e0) (Z.mul z.e0 b.e0)
                   (Z.add (Z.mul z.e1 a.e1) (Z.add (Z.mul z.e2 a.e2) (Z.add (Z.mul z.e3 a.e3) (Z.mul z.e4 a.e4))))
                   (Z.add (Z.mul z.e1 b.e1) (Z.add (Z.mul z.e2 b.e2) (Z.add (Z.mul z.e3 b.e3) (Z.mul z.e4 b.e4)))))
  exact Z.eq_trans s0 p01234

/-- Main Theorem 4c: Exact Hodge 1-Laplacian quadratic form identity:
    `zᵀ L₁ z = ||B₁ z||² + ||B₂ᵀ z||²`. -/
theorem hodge_laplacian_quadform_eq (z : Vec5) :
    Z.eq (dot5 z (L1Partial z)) (Z.add (normSq4 (B1 z)) (Z.sq (B2TPartial z))) := by
  unfold L1Partial
  have hadd := dot5_add_right z (B1T (B1 z)) (B2Partial (B2TPartial z))
  have h1 := B1_adjoint z (B1 z)
  have h2 := B2Partial_adjoint z (B2TPartial z)
  exact Z.eq_trans hadd (Z.eq_add h1 h2)

theorem normSq4_nonneg (v : Vec4) : Z.le Z.zero (normSq4 v) :=
  Z.le_add_nonneg (Z.le_add_nonneg (Z.sq_nonneg v.v0) (Z.sq_nonneg v.v1))
                  (Z.le_add_nonneg (Z.sq_nonneg v.v2) (Z.sq_nonneg v.v3))

theorem normSq4_eq_zero_iff (v : Vec4) : Z.eq (normSq4 v) Z.zero ↔ vec4Eq v vec4Zero := by
  constructor
  · intro h
    have h01 := Z.le_add_nonneg (Z.sq_nonneg v.v0) (Z.sq_nonneg v.v1)
    have h23 := Z.le_add_nonneg (Z.sq_nonneg v.v2) (Z.sq_nonneg v.v3)
    have z01 := Z.add_nonneg_eq_zero_left h01 h23 h
    have z23 := Z.add_nonneg_eq_zero_right h01 h23 h
    exact ⟨(Z.sq_eq_zero_iff v.v0).mp (Z.add_nonneg_eq_zero_left (Z.sq_nonneg v.v0) (Z.sq_nonneg v.v1) z01),
           (Z.sq_eq_zero_iff v.v1).mp (Z.add_nonneg_eq_zero_right (Z.sq_nonneg v.v0) (Z.sq_nonneg v.v1) z01),
           (Z.sq_eq_zero_iff v.v2).mp (Z.add_nonneg_eq_zero_left (Z.sq_nonneg v.v2) (Z.sq_nonneg v.v3) z23),
           (Z.sq_eq_zero_iff v.v3).mp (Z.add_nonneg_eq_zero_right (Z.sq_nonneg v.v2) (Z.sq_nonneg v.v3) z23)⟩
  · intro ⟨h0, h1, h2, h3⟩
    have z01 := Z.eq_trans (Z.eq_add ((Z.sq_eq_zero_iff v.v0).mpr h0) ((Z.sq_eq_zero_iff v.v1).mpr h1)) (Z.add_zero Z.zero)
    have z23 := Z.eq_trans (Z.eq_add ((Z.sq_eq_zero_iff v.v2).mpr h2) ((Z.sq_eq_zero_iff v.v3).mpr h3)) (Z.add_zero Z.zero)
    exact Z.eq_trans (Z.eq_add z01 z23) (Z.add_zero Z.zero)

/-- Main Theorem 4d: Positive semi-definiteness of Hodge 1-Laplacian quadratic form:
    `zᵀ L₁ z >= 0` for all `z`. -/
theorem hodge_laplacian_psd_quadform (z : Vec5) :
    Z.le Z.zero (dot5 z (L1Partial z)) := by
  have hge := Z.le_add_nonneg (normSq4_nonneg (B1 z)) (Z.sq_nonneg (B2TPartial z))
  exact Z.le_of_eq_right hge (Z.eq_symm (hodge_laplacian_quadform_eq z))

/-- Main Theorem 4e: Exact characterization of harmonic 1-cycles:
    `zᵀ L₁ z = 0 ↔ (B₁ z = 0 ∧ B₂ᵀ z = 0)` (unfilled topological loops = missing convergences). -/
theorem harmonic_cycle_iff (z : Vec5) :
    Z.eq (dot5 z (L1Partial z)) Z.zero ↔ (vec4Eq (B1 z) vec4Zero ∧ Z.eq (B2TPartial z) Z.zero) := by
  constructor
  · intro h
    have hsum := Z.eq_trans (Z.eq_symm (hodge_laplacian_quadform_eq z)) h
    have hb1 := Z.add_nonneg_eq_zero_left (normSq4_nonneg (B1 z)) (Z.sq_nonneg (B2TPartial z)) hsum
    have hb2 := Z.add_nonneg_eq_zero_right (normSq4_nonneg (B1 z)) (Z.sq_nonneg (B2TPartial z)) hsum
    exact ⟨(normSq4_eq_zero_iff (B1 z)).mp hb1, (Z.sq_eq_zero_iff (B2TPartial z)).mp hb2⟩
  · intro ⟨hb1, hb2⟩
    have h1 := (normSq4_eq_zero_iff (B1 z)).mpr hb1
    have h2 := (Z.sq_eq_zero_iff (B2TPartial z)).mpr hb2
    exact Z.eq_trans (hodge_laplacian_quadform_eq z)
      (Z.eq_trans (Z.eq_add h1 h2) (Z.add_zero Z.zero))

/-- Quadratic form identity for `L1Filled`: `zᵀ L₁_filled z = ||B₁ z||² + (B₂ᵀ_0 z)² + (B₂ᵀ_1 z)²`. -/
theorem hodge_filled_quadform_eq (z : Vec5) :
    Z.eq (dot5 z (L1Filled z))
         (Z.add (normSq4 (B1 z)) (Z.add (Z.sq (B2TPartial z)) (Z.sq (B2TFace1 z)))) := by
  unfold L1Filled
  exact Z.eq_trans (dot5_add_right z (B1T (B1 z)) (B2Filled (B2TPartial z) (B2TFace1 z)))
    (Z.eq_add (B1_adjoint z (B1 z)) (B2Filled_adjoint z (B2TPartial z) (B2TFace1 z)))

/-- Concrete non-zero harmonic 1-cycle witness `zHole = (1, 1, 2, 3, -3)` detecting
    the unfilled triangle `t1 = (0, 2, 3)` in `K_partial` (`||zHole||² = 24 > 0`). -/
def zHole : Vec5 := ⟨Z.ofNat 1, Z.ofNat 1, Z.ofNat 2, Z.ofNat 3, Z.negOfNat 3⟩

/-- Main Theorem 4f: `zHole` is strictly non-zero (`||zHole||² = 24 > 0`), lies in `ker(L1Partial)`,
    and filling the missing 2-simplex `t1 = (0, 2, 3)` lifts its Hodge energy to `64 > 0`. -/
theorem hodge_hole_witness_and_fill :
    Z.lt Z.zero (normSq5 zHole) ∧
    Z.eq (dot5 zHole (L1Partial zHole)) Z.zero ∧
    Z.lt Z.zero (dot5 zHole (L1Filled zHole)) := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 + 0 < 24 + 0
    exact Nat.succ_le_succ (Nat.zero_le 23)
  · refine (harmonic_cycle_iff zHole).mpr ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  · have hq := hodge_filled_quadform_eq zHole
    have hpos : Z.lt Z.zero (Z.add (normSq4 (B1 zHole))
                  (Z.add (Z.sq (B2TPartial zHole)) (Z.sq (B2TFace1 zHole)))) := by
      -- (B1 zHole) = 0, (B2TPartial zHole) = 0, (B2TFace1 zHole) = 2 + 3 - (-3) = 8, 8^2 = 64
      change 0 + 64 < 128 + 0
      exact Nat.le_add_right 65 63
    exact Z.lt_of_eq_right hpos (Z.eq_symm hq)

private theorem z_eq_of_sub_zero {a b : Z} (h : Z.eq (Z.sub a b) Z.zero) : Z.eq a b := by
  change (a.p + b.n) + 0 = 0 + (a.n + b.p) at h
  rw [Nat.add_zero, Nat.zero_add] at h
  change a.p + b.n = b.p + a.n
  rw [Nat.add_comm b.p a.n]
  exact h

private theorem z_add_neg_zero {a b : Z} (h : Z.eq (Z.add a b) Z.zero) : Z.eq b (Z.neg a) := by
  change (a.p + b.p) + 0 = 0 + (a.n + b.n) at h
  rw [Nat.add_zero, Nat.zero_add] at h
  change b.p + a.p = a.n + b.n
  rw [Nat.add_comm b.p a.p]
  exact h

private theorem z_eq_zero_of_add_self_zero {a : Z} (h : Z.eq (Z.add a a) Z.zero) : Z.eq a Z.zero := by
  have h2 := Z.eq_trans (Z.eq_symm (Z.add_self_eq_two_mul a)) h
  exact Z.eq_mul_nat_pos_zero (Z.eq_trans (Z.mul_comm a (Z.ofNat 2)) h2)

/-- Main Theorem 4g: Filling the missing convergence bridge `t1 = (0, 2, 3)` eliminates
    ALL harmonic 1-cycles: `ker(L1Filled) = {0}` (Betti_1 drops `1 -> 0`). -/
theorem hodge_filled_kernel_trivial (z : Vec5) (h : Z.eq (dot5 z (L1Filled z)) Z.zero) :
    vec5Eq z vec5Zero := by
  have hsum := Z.eq_trans (Z.eq_symm (hodge_filled_quadform_eq z)) h
  have h23 := Z.le_add_nonneg (Z.sq_nonneg (B2TPartial z)) (Z.sq_nonneg (B2TFace1 z))
  have hb1 : vec4Eq (B1 z) vec4Zero :=
    (normSq4_eq_zero_iff (B1 z)).mp (Z.add_nonneg_eq_zero_left (normSq4_nonneg (B1 z)) h23 hsum)
  have hfaces := Z.add_nonneg_eq_zero_right (normSq4_nonneg (B1 z)) h23 hsum
  have hf0 : Z.eq (B2TPartial z) Z.zero :=
    (Z.sq_eq_zero_iff _).mp (Z.add_nonneg_eq_zero_left (Z.sq_nonneg _) (Z.sq_nonneg _) hfaces)
  have hf1 : Z.eq (B2TFace1 z) Z.zero :=
    (Z.sq_eq_zero_iff _).mp (Z.add_nonneg_eq_zero_right (Z.sq_nonneg _) (Z.sq_nonneg _) hfaces)
  obtain ⟨_, hv1, hv2, hv3⟩ := hb1
  -- From hv1: e0 - e1 = 0 => e0 = e1
  have he01 : Z.eq z.e0 z.e1 := z_eq_of_sub_zero hv1
  -- From hf0: (e0 + e1) - e2 = 0 => e2 = e0 + e1 = e0 + e0
  have he2_eq : Z.eq z.e2 (Z.add z.e0 z.e0) :=
    Z.eq_trans (Z.eq_symm (z_eq_of_sub_zero hf0)) (Z.eq_add (Z.eq_refl z.e0) (Z.eq_symm he01))
  -- From hv2: (e1 + e2) - e3 = 0 => e3 = e1 + e2 = e0 + (e0 + e0)
  have he3_eq : Z.eq z.e3 (Z.add z.e0 (Z.add z.e0 z.e0)) :=
    Z.eq_trans (Z.eq_symm (z_eq_of_sub_zero hv2)) (Z.eq_add (Z.eq_symm he01) he2_eq)
  -- From hv3: e3 + e4 = 0 => e4 = -e3
  have he4_eq : Z.eq z.e4 (Z.neg z.e3) := z_add_neg_zero hv3
  -- From hf1: (e2 + e3) - e4 = 0 => e2 + e3 = e4 = -e3 => e2 + (e3 + e3) = 0
  have he23_e4 : Z.eq (Z.add z.e2 z.e3) z.e4 := z_eq_of_sub_zero hf1
  have he23_nege3 : Z.eq (Z.add z.e2 z.e3) (Z.neg z.e3) := Z.eq_trans he23_e4 he4_eq
  -- Add e3 to both sides: (e2 + e3) + e3 = 0
  have h8e0_step : Z.eq (Z.add (Z.add z.e2 z.e3) z.e3) Z.zero :=
    Z.eq_trans (Z.eq_add he23_nege3 (Z.eq_refl z.e3))
      (Z.eq_trans (Z.add_comm (Z.neg z.e3) z.e3) (Z.add_neg_cancel z.e3))
  -- Substitute e2 = 2*e0, e3 = 3*e0 => 8*e0 = 0
  have h2e0 : Z.eq z.e2 (Z.mul z.e0 (Z.ofNat 2)) :=
    Z.eq_trans he2_eq (Z.eq_trans (Z.add_self_eq_two_mul z.e0) (Z.mul_comm (Z.ofNat 2) z.e0))
  have h3e0 : Z.eq z.e3 (Z.mul z.e0 (Z.ofNat 3)) := by
    have hmul3 : Z.eq (Z.add z.e0 (Z.add z.e0 z.e0)) (Z.mul z.e0 (Z.ofNat 3)) := by
      change (z.e0.p + (z.e0.p + z.e0.p)) + (z.e0.p * 0 + z.e0.n * 3) =
             (z.e0.p * 3 + z.e0.n * 0) + (z.e0.n + (z.e0.n + z.e0.n))
      rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      have hp : z.e0.p * 3 = z.e0.p + (z.e0.p + z.e0.p) := by
        change ((0 + z.e0.p) + z.e0.p) + z.e0.p = z.e0.p + (z.e0.p + z.e0.p)
        rw [Nat.zero_add, Nat.add_assoc]
      have hn : z.e0.n * 3 = z.e0.n + (z.e0.n + z.e0.n) := by
        change ((0 + z.e0.n) + z.e0.n) + z.e0.n = z.e0.n + (z.e0.n + z.e0.n)
        rw [Nat.zero_add, Nat.add_assoc]
      rw [hp, hn]
    exact Z.eq_trans he3_eq hmul3
  have h5e0 : Z.eq (Z.add z.e2 z.e3) (Z.mul z.e0 (Z.ofNat 5)) := by
    have hadd23 : Z.eq (Z.add (Z.mul z.e0 (Z.ofNat 2)) (Z.mul z.e0 (Z.ofNat 3)))
                       (Z.mul z.e0 (Z.ofNat 5)) :=
      Z.eq_symm (Z.mul_add z.e0 (Z.ofNat 2) (Z.ofNat 3))
    exact Z.eq_trans (Z.eq_add h2e0 h3e0) hadd23
  have h8e0 : Z.eq (Z.mul z.e0 (Z.ofNat 8)) Z.zero := by
    have hadd53 : Z.eq (Z.add (Z.mul z.e0 (Z.ofNat 5)) (Z.mul z.e0 (Z.ofNat 3)))
                       (Z.mul z.e0 (Z.ofNat 8)) :=
      Z.eq_symm (Z.mul_add z.e0 (Z.ofNat 5) (Z.ofNat 3))
    exact Z.eq_trans (Z.eq_symm hadd53) (Z.eq_trans (Z.eq_symm (Z.eq_add h5e0 h3e0)) h8e0_step)
  have he0 : Z.eq z.e0 Z.zero := Z.eq_mul_nat_pos_zero h8e0
  have he1 : Z.eq z.e1 Z.zero := Z.eq_trans (Z.eq_symm he01) he0
  have he2 : Z.eq z.e2 Z.zero :=
    Z.eq_trans he2_eq (Z.eq_trans (Z.eq_add he0 he0) (Z.add_zero Z.zero))
  have he3 : Z.eq z.e3 Z.zero :=
    Z.eq_trans he3_eq (Z.eq_trans (Z.eq_add he0 (Z.eq_trans (Z.eq_add he0 he0) (Z.add_zero Z.zero))) (Z.add_zero Z.zero))
  have he4 : Z.eq z.e4 Z.zero :=
    Z.eq_trans he4_eq (Z.eq_neg he3)
  exact ⟨he0, he1, he2, he3, he4⟩

end Hodge

end BraidCore
