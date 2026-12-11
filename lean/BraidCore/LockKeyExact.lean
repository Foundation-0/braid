/-
  BraidCore.LockKeyExact — Exact Z^3 and Q^3 Lock x Key Obstruction-Cancellation
  Certificates & Carrier-Typed Anti-Smuggling Guard (Pure-Init Lean 4.36.0, [] axioms).
-/

import BraidCore.ExactArith

namespace BraidCore

/-- 3-channel exact integer obstruction / cancellation vector. -/
structure Vec3 where
  x : Z
  y : Z
  z : Z
  deriving DecidableEq, Repr

namespace Vec3

def zero : Vec3 := ⟨Z.zero, Z.zero, Z.zero⟩

def add (a b : Vec3) : Vec3 :=
  ⟨Z.add a.x b.x, Z.add a.y b.y, Z.add a.z b.z⟩

def eq (a b : Vec3) : Prop :=
  Z.eq a.x b.x ∧ Z.eq a.y b.y ∧ Z.eq a.z b.z

def dot (a b : Vec3) : Z :=
  Z.add (Z.mul a.x b.x) (Z.add (Z.mul a.y b.y) (Z.mul a.z b.z))

def normSq (a : Vec3) : Z :=
  Z.add (Z.sq a.x) (Z.add (Z.sq a.y) (Z.sq a.z))

theorem normSq_nonneg (a : Vec3) : Z.le Z.zero (normSq a) :=
  Z.le_add_nonneg (Z.sq_nonneg a.x) (Z.le_add_nonneg (Z.sq_nonneg a.y) (Z.sq_nonneg a.z))

theorem normSq_eq_zero_iff (a : Vec3) : Z.eq (normSq a) Z.zero ↔ eq a zero := by
  constructor
  · intro h
    have hyz : Z.le Z.zero (Z.add (Z.sq a.y) (Z.sq a.z)) :=
      Z.le_add_nonneg (Z.sq_nonneg a.y) (Z.sq_nonneg a.z)
    have hxSq : Z.eq (Z.sq a.x) Z.zero :=
      Z.add_nonneg_eq_zero_left (Z.sq_nonneg a.x) hyz h
    have hyzZero : Z.eq (Z.add (Z.sq a.y) (Z.sq a.z)) Z.zero :=
      Z.add_nonneg_eq_zero_right (Z.sq_nonneg a.x) hyz h
    have hySq : Z.eq (Z.sq a.y) Z.zero :=
      Z.add_nonneg_eq_zero_left (Z.sq_nonneg a.y) (Z.sq_nonneg a.z) hyzZero
    have hzSq : Z.eq (Z.sq a.z) Z.zero :=
      Z.add_nonneg_eq_zero_right (Z.sq_nonneg a.y) (Z.sq_nonneg a.z) hyzZero
    exact ⟨(Z.sq_eq_zero_iff a.x).mp hxSq,
           (Z.sq_eq_zero_iff a.y).mp hySq,
           (Z.sq_eq_zero_iff a.z).mp hzSq⟩
  · intro ⟨hx, hy, hz⟩
    have hxSq : Z.eq (Z.sq a.x) Z.zero := (Z.sq_eq_zero_iff a.x).mpr hx
    have hySq : Z.eq (Z.sq a.y) Z.zero := (Z.sq_eq_zero_iff a.y).mpr hy
    have hzSq : Z.eq (Z.sq a.z) Z.zero := (Z.sq_eq_zero_iff a.z).mpr hz
    have hyz : Z.eq (Z.add (Z.sq a.y) (Z.sq a.z)) Z.zero :=
      Z.eq_trans (Z.eq_add hySq hzSq) (Z.add_zero Z.zero)
    exact Z.eq_trans (Z.eq_add hxSq hyz) (Z.add_zero Z.zero)

private theorem z_add3_rearrange (a1 a2 a3 b1 b2 b3 : Z) :
    Z.eq (Z.add (Z.add a1 b1) (Z.add (Z.add a2 b2) (Z.add a3 b3)))
         (Z.add (Z.add a1 (Z.add a2 a3)) (Z.add b1 (Z.add b2 b3))) := by
  have h23 := Z.add4_swap a2 b2 a3 b3
  have h1 := Z.eq_add (Z.eq_refl (Z.add a1 b1)) h23
  exact Z.eq_trans h1 (Z.add4_swap a1 b1 (Z.add a2 a3) (Z.add b2 b3))

/-- Exact squared-norm expansion `||ω + γ||^2 = ||ω||^2 + (2<ω,γ> + ||γ||^2)`. -/
theorem normSq_add_identity (ω γ : Vec3) :
    Z.eq (normSq (add ω γ))
         (Z.add (normSq ω) (Z.add (Z.mul (Z.ofNat 2) (dot ω γ)) (normSq γ))) := by
  unfold normSq add dot
  have hx := Z.add_sq_identity ω.x γ.x
  have hy := Z.add_sq_identity ω.y γ.y
  have hz := Z.add_sq_identity ω.z γ.z
  have hstep1 := Z.eq_add hx (Z.eq_add hy hz)
  have hstep2 := z_add3_rearrange
    (Z.sq ω.x) (Z.sq ω.y) (Z.sq ω.z)
    (Z.add (Z.mul (Z.ofNat 2) (Z.mul ω.x γ.x)) (Z.sq γ.x))
    (Z.add (Z.mul (Z.ofNat 2) (Z.mul ω.y γ.y)) (Z.sq γ.y))
    (Z.add (Z.mul (Z.ofNat 2) (Z.mul ω.z γ.z)) (Z.sq γ.z))
  have hstep3 := z_add3_rearrange
    (Z.mul (Z.ofNat 2) (Z.mul ω.x γ.x))
    (Z.mul (Z.ofNat 2) (Z.mul ω.y γ.y))
    (Z.mul (Z.ofNat 2) (Z.mul ω.z γ.z))
    (Z.sq γ.x) (Z.sq γ.y) (Z.sq γ.z)
  have hdist1 : Z.eq (Z.add (Z.mul (Z.ofNat 2) (Z.mul ω.y γ.y))
                            (Z.mul (Z.ofNat 2) (Z.mul ω.z γ.z)))
                     (Z.mul (Z.ofNat 2) (Z.add (Z.mul ω.y γ.y) (Z.mul ω.z γ.z))) :=
    Z.eq_symm (Z.mul_add (Z.ofNat 2) (Z.mul ω.y γ.y) (Z.mul ω.z γ.z))
  have hdist2 : Z.eq (Z.add (Z.mul (Z.ofNat 2) (Z.mul ω.x γ.x))
                            (Z.add (Z.mul (Z.ofNat 2) (Z.mul ω.y γ.y))
                                   (Z.mul (Z.ofNat 2) (Z.mul ω.z γ.z))))
                     (Z.mul (Z.ofNat 2) (Z.add (Z.mul ω.x γ.x)
                            (Z.add (Z.mul ω.y γ.y) (Z.mul ω.z γ.z)))) :=
    Z.eq_trans (Z.eq_add (Z.eq_refl _) hdist1)
      (Z.eq_symm (Z.mul_add (Z.ofNat 2) (Z.mul ω.x γ.x)
                            (Z.add (Z.mul ω.y γ.y) (Z.mul ω.z γ.z))))
  have htail := Z.eq_trans hstep3 (Z.eq_add hdist2 (Z.eq_refl _))
  exact Z.eq_trans hstep1 (Z.eq_trans hstep2 (Z.eq_add (Z.eq_refl _) htail))

/-- Main Theorem 3a: Exact Lock x Key squared-norm reduction certificate over Z^3:
    `||ω + γ||^2 < ||ω||^2 ↔ 2<ω,γ> + ||γ||^2 < 0`. -/
theorem lock_key_strict_reduction (ω γ : Vec3) :
    Z.lt (normSq (add ω γ)) (normSq ω) ↔
    Z.lt (Z.add (Z.mul (Z.ofNat 2) (dot ω γ)) (normSq γ)) Z.zero := by
  have hid := normSq_add_identity ω γ
  constructor
  · intro h
    have h' := Z.lt_of_eq_left (Z.eq_symm hid) h
    exact (Z.add_lt_left_iff (normSq ω) (Z.add (Z.mul (Z.ofNat 2) (dot ω γ)) (normSq γ))).mp h'
  · intro h
    have h' := (Z.add_lt_left_iff (normSq ω) (Z.add (Z.mul (Z.ofNat 2) (dot ω γ)) (normSq γ))).mpr h
    exact Z.lt_of_eq_left hid h'

/-- Main Theorem 3b: Exact multi-key annihilation certificate over Z^3. -/
theorem lock_key_exact_annihilation (ω γ₁ γ₂ : Vec3) :
    eq (add ω (add γ₁ γ₂)) zero ↔ Z.eq (normSq (add ω (add γ₁ γ₂))) Z.zero :=
  (normSq_eq_zero_iff (add ω (add γ₁ γ₂))).symm

end Vec3

/-- Common-denominator exact Q^3 vector `v / (denPred + 1)`.
    Any finite tuple of exact rationals can be placed over a common positive denominator. -/
structure QVec3 where
  num : Vec3
  denPred : Nat
  deriving DecidableEq, Repr

namespace QVec3

def add (a b : QVec3) : QVec3 :=
  let da := Z.ofNat (a.denPred + 1)
  let db := Z.ofNat (b.denPred + 1)
  ⟨⟨Z.add (Z.mul a.num.x db) (Z.mul b.num.x da),
    Z.add (Z.mul a.num.y db) (Z.mul b.num.y da),
    Z.add (Z.mul a.num.z db) (Z.mul b.num.z da)⟩,
   (a.denPred + 1) * (b.denPred + 1) - 1⟩

def scaleVec (s : Z) (v : Vec3) : Vec3 :=
  ⟨Z.mul v.x s, Z.mul v.y s, Z.mul v.z s⟩

def normSqQ (v : QVec3) : Q :=
  ⟨Vec3.normSq v.num, (v.denPred + 1) * (v.denPred + 1) - 1⟩

def dotQ (a b : QVec3) : Q :=
  ⟨Vec3.dot a.num b.num, (a.denPred + 1) * (b.denPred + 1) - 1⟩

def eqZero (v : QVec3) : Prop := Vec3.eq v.num Vec3.zero

private theorem scale_normSq (s : Z) (v : Vec3) :
    Z.eq (Vec3.normSq (scaleVec s v)) (Z.mul (Vec3.normSq v) (Z.sq s)) := by
  unfold Vec3.normSq scaleVec Z.sq
  have hmulSq : ∀ a : Z, Z.eq (Z.mul (Z.mul a s) (Z.mul a s)) (Z.mul (Z.mul a a) (Z.mul s s)) := by
    intro a
    have h1 := Z.mul_assoc (Z.mul a s) a s
    have h2 := Z.mul_assoc a s a
    have h3 := Z.eq_mul_left a (Z.mul_comm s a)
    have h4 := Z.eq_symm (Z.mul_assoc a a s)
    have h5 := Z.eq_trans h2 (Z.eq_trans h3 h4)
    have h6 := Z.eq_mul_right s h5
    exact Z.eq_trans (Z.eq_symm h1) (Z.eq_trans h6 (Z.mul_assoc (Z.mul a a) s s))
  have hx := hmulSq v.x
  have hy := hmulSq v.y
  have hz := hmulSq v.z
  have hyz := Z.eq_trans (Z.eq_add hy hz) (Z.eq_symm (Z.add_mul (Z.mul v.y v.y) (Z.mul v.z v.z) (Z.mul s s)))
  exact Z.eq_trans (Z.eq_add hx hyz)
    (Z.eq_symm (Z.add_mul (Z.mul v.x v.x) (Z.add (Z.mul v.y v.y) (Z.mul v.z v.z)) (Z.mul s s)))

/-- Exact rational strict-reduction certificate over Q^3 with shared denominator:
    `||ω + γ||_Q^2 < ||ω||_Q^2 ↔ 2<ω,γ>_Q + ||γ||_Q^2 < 0`. -/
theorem lock_key_strict_reduction_q (ω γ : Vec3) (d : Nat) :
    Q.lt (normSqQ ⟨Vec3.add ω γ, d⟩) (normSqQ ⟨ω, d⟩) ↔
    Z.lt (Z.add (Z.mul (Z.ofNat 2) (Vec3.dot ω γ)) (Vec3.normSq γ)) Z.zero := by
  unfold Q.lt normSqQ Q.den
  have hiff := Z.mul_pos_nat_lt_iff (Vec3.normSq (Vec3.add ω γ)) (Vec3.normSq ω)
    ((d + 1) * (d + 1) - 1)
  exact Iff.trans hiff (Vec3.lock_key_strict_reduction ω γ)

/-- Exact rational multi-key annihilation certificate over Q^3. -/
theorem lock_key_exact_annihilation_q (ω γ₁ γ₂ : Vec3) (d : Nat) :
    eqZero ⟨Vec3.add ω (Vec3.add γ₁ γ₂), d⟩ ↔
    Q.eq (normSqQ ⟨Vec3.add ω (Vec3.add γ₁ γ₂), d⟩) Q.zero :=
  Iff.trans (Vec3.lock_key_exact_annihilation ω γ₁ γ₂)
    (Q.eq_zero_iff (normSqQ ⟨Vec3.add ω (Vec3.add γ₁ γ₂), d⟩)).symm

end QVec3

/-- Carrier space tags for anti-smuggling type compatibility. -/
inductive CarrierSpace where
  | simplex
  | signedVector
  | integerLattice
  | formalKernel
  | spectralManifold
  deriving DecidableEq, Repr

structure TypedVector where
  carrier : CarrierSpace
  vec : Vec3
  deriving DecidableEq, Repr

def CanCancelTyped (lock key : TypedVector) : Prop :=
  lock.carrier = key.carrier ∧ Z.lt (Vec3.normSq (Vec3.add lock.vec key.vec)) (Vec3.normSq lock.vec)

/-- Anti-smuggling guard: mismatched carrier spaces can NEVER cancel, even when
    their raw numerical vectors annihilate identically. -/
theorem anti_smuggling_carrier_guard (lock key : TypedVector)
    (hMismatch : lock.carrier ≠ key.carrier) :
    ¬ CanCancelTyped lock key :=
  fun ⟨hEq, _⟩ => hMismatch hEq

end BraidCore
