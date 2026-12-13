/-
  BraidCore.ExactArith — Constructive Signed Integers (Z) and Exact Rationals (Q)
  with Literal [] Axioms (Pure-Init Lean 4.36.0, zero Mathlib, zero propext).
-/

namespace BraidCore

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [Nat.mul_add, nat_mul_assoc a b c]

private theorem nat_add_right_cancel {a b : Nat} : ∀ {k}, a + k = b + k → a = b
  | 0, h => h
  | _ + 1, h => nat_add_right_cancel (Nat.succ.inj h)

private theorem nat_exists_eq_add_of_le {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ hd⟩

private theorem nat_le_of_add_le_add_right {a b k : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  have hre : (a + k) + d = (a + d) + k := by
    rw [Nat.add_assoc a k d, Nat.add_comm k d, ← Nat.add_assoc a d k]
  rw [hre] at hd
  have hba : b = a + d := nat_add_right_cancel hd
  rw [hba]
  exact Nat.le_add_right a d

private theorem nat_lt_of_add_lt_add_right {a b k : Nat} (h : a + k < b + k) : a < b := by
  have h1 : (a + 1) + k ≤ b + k := by
    rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
    exact h
  exact nat_le_of_add_le_add_right h1

private theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (k : Nat) : a + k ≤ b + k := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le h
  rw [hd, Nat.add_assoc, Nat.add_comm d k, ← Nat.add_assoc]
  exact Nat.le_add_right (a + k) d

private theorem nat_add_lt_add_right {a b : Nat} (h : a < b) (k : Nat) : a + k < b + k := by
  have h1 : (a + 1) + k ≤ b + k := nat_add_le_add_right h k
  rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc] at h1
  exact h1

private theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h3 : a + c ≤ b + c := nat_add_le_add_right h1 c
  have h4 : b + c ≤ b + d := by
    rw [Nat.add_comm b c, Nat.add_comm b d]
    exact nat_add_le_add_right h2 b
  exact Nat.le_trans h3 h4

private theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) : ∀ k, a * k ≤ b * k
  | 0 => Nat.le_refl 0
  | k + 1 => nat_add_le_add (nat_mul_le_mul_right h k) h

private theorem nat_mul_lt_mul_of_pos_right {a b k : Nat} (h : a < b) : a * (k + 1) < b * (k + 1) := by
  have hle : a * k ≤ b * k := nat_mul_le_mul_right (Nat.le_of_lt h) k
  change a * k + a < b * k + b
  have h1 : a * k + (a + 1) ≤ b * k + b := nat_add_le_add hle h
  rw [← Nat.add_assoc] at h1
  exact h1

private theorem nat_lt_of_mul_lt_mul_right {a b k : Nat} (h : a * (k + 1) < b * (k + 1)) : a < b := by
  match Nat.lt_or_ge a b with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    have hle : b * (k + 1) ≤ a * (k + 1) := nat_mul_le_mul_right hge (k + 1)
    exact absurd (Nat.lt_of_lt_of_le h hle) (Nat.lt_irrefl _)

private theorem nat_le_of_mul_le_mul_right {a b k : Nat} (h : a * (k + 1) ≤ b * (k + 1)) : a ≤ b := by
  match Nat.lt_or_ge b a with
  | Or.inl hlt =>
    have hgt : b * (k + 1) < a * (k + 1) := nat_mul_lt_mul_of_pos_right hlt
    exact absurd (Nat.lt_of_le_of_lt h hgt) (Nat.lt_irrefl _)
  | Or.inr hge => exact hge

private theorem nat_mul_right_cancel {a b k : Nat} (h : a * (k + 1) = b * (k + 1)) : a = b := by
  have h1 : a ≤ b := nat_le_of_mul_le_mul_right (Nat.le_of_eq h)
  have h2 : b ≤ a := nat_le_of_mul_le_mul_right (Nat.le_of_eq h.symm)
  exact Nat.le_antisymm h1 h2

private theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

private theorem nat_add_congr {a b c d : Nat} (h1 : a = b) (h2 : c = d) : a + c = b + d := by
  rw [h1, h2]

private theorem nat_sq_shift_identity (x m : Nat) :
    x * x + (x + m) * (x + m) = (x * (x + m) + (x + m) * x) + m * m := by
  have h1 : (x + m) * (x + m) = (x * (x + m)) + (m * x + m * m) := by
    rw [nat_add_mul x m (x + m), Nat.mul_add m x m]
  have h2 : x * x + (x * (x + m) + (m * x + m * m)) =
      (x * (x + m) + (x * x + m * x)) + m * m := by
    rw [← Nat.add_assoc (x * (x + m)) (m * x) (m * m),
        ← Nat.add_assoc (x * x) (x * (x + m) + m * x) (m * m),
        ← Nat.add_assoc (x * x) (x * (x + m)) (m * x),
        Nat.add_comm (x * x) (x * (x + m)),
        Nat.add_assoc (x * (x + m)) (x * x) (m * x)]
  have h3 : x * x + m * x = (x + m) * x := (nat_add_mul x m x).symm
  rw [h1, h2, h3]

private theorem nat_sq_eq_zero_of_diff_sq_zero {p n : Nat} (h : p * p + n * n = p * n + n * p) : p = n := by
  match Nat.lt_or_ge p n with
  | Or.inl hlt =>
    obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le hlt
    have hn : n = p + (d + 1) := by
      change n = (p + 1) + d at hd
      rw [hd, Nat.add_assoc, Nat.add_comm 1 d]
    rw [hn] at h
    rw [nat_sq_shift_identity p (d + 1)] at h
    have h0 : (d + 1) * (d + 1) = 0 := by
      have h' : (d + 1) * (d + 1) + (p * (p + (d + 1)) + (p + (d + 1)) * p) =
          0 + (p * (p + (d + 1)) + (p + (d + 1)) * p) := by
        rw [Nat.add_comm, Nat.zero_add]
        exact h
      exact nat_add_right_cancel h'
    have hpos : 0 < (d + 1) * (d + 1) := by
      change 0 < (d + 1) * d + (d + 1)
      exact Nat.succ_le_succ (Nat.zero_le _)
    rw [h0] at hpos
    exact absurd hpos (Nat.lt_irrefl 0)
  | Or.inr hge =>
    match Nat.lt_or_ge n p with
    | Or.inl hlt =>
      obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le hlt
      have hp : p = n + (d + 1) := by
        change p = (n + 1) + d at hd
        rw [hd, Nat.add_assoc, Nat.add_comm 1 d]
      rw [hp] at h
      rw [Nat.add_comm ((n + (d + 1)) * (n + (d + 1))) (n * n),
          Nat.add_comm ((n + (d + 1)) * n) (n * (n + (d + 1))),
          nat_sq_shift_identity n (d + 1)] at h
      have h0 : (d + 1) * (d + 1) = 0 := by
        have h' : (d + 1) * (d + 1) + (n * (n + (d + 1)) + (n + (d + 1)) * n) =
            0 + (n * (n + (d + 1)) + (n + (d + 1)) * n) := by
          rw [Nat.add_comm, Nat.zero_add]
          exact h
        exact nat_add_right_cancel h'
      have hpos : 0 < (d + 1) * (d + 1) := by
        change 0 < (d + 1) * d + (d + 1)
        exact Nat.succ_le_succ (Nat.zero_le _)
      rw [h0] at hpos
      exact absurd hpos (Nat.lt_irrefl 0)
    | Or.inr hge2 => exact Nat.le_antisymm hge2 hge

/-- Constructive signed integer represented as `(p, n)` denoting `p - n`. -/
structure Z where
  p : Nat
  n : Nat
  deriving DecidableEq, Repr

namespace Z

def ofNat (k : Nat) : Z := ⟨k, 0⟩
def negOfNat (k : Nat) : Z := ⟨0, k⟩
def zero : Z := ⟨0, 0⟩
def one : Z := ⟨1, 0⟩
def add (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def neg (a : Z) : Z := ⟨a.n, a.p⟩
def sub (a b : Z) : Z := add a (neg b)
def mul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def sq (a : Z) : Z := mul a a

def eq (a b : Z) : Prop := a.p + b.n = b.p + a.n
def le (a b : Z) : Prop := a.p + b.n ≤ b.p + a.n
def lt (a b : Z) : Prop := a.p + b.n < b.p + a.n

theorem eq_refl (a : Z) : eq a a := rfl
theorem eq_symm {a b : Z} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : Z} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  change a.p + b.n = b.p + a.n at h1
  change b.p + c.n = c.p + b.n at h2
  change a.p + c.n = c.p + a.n
  have hsum : (a.p + b.n) + (b.p + c.n) = (b.p + a.n) + (c.p + b.n) := nat_add_congr h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_add_right_cancel hsum

theorem eq_add {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (add a c) (add b d) := by
  change a.p + b.n = b.p + a.n at h1
  change c.p + d.n = d.p + c.n at h2
  change (a.p + c.p) + (b.n + d.n) = (b.p + d.p) + (a.n + c.n)
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n, h1, h2]

theorem eq_neg {a b : Z} (h : eq a b) : eq (neg a) (neg b) := by
  change a.p + b.n = b.p + a.n at h
  change a.n + b.p = b.n + a.p
  rw [Nat.add_comm a.n b.p, Nat.add_comm b.n a.p]
  exact h.symm

theorem eq_sub {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (sub a c) (sub b d) :=
  eq_add h1 (eq_neg h2)

theorem add_comm (a b : Z) : eq (add a b) (add b a) := by
  change (a.p + b.p) + (b.n + a.n) = (b.p + a.p) + (a.n + b.n)
  rw [Nat.add_comm a.p b.p, Nat.add_comm a.n b.n]

theorem add_assoc (a b c : Z) : eq (add (add a b) c) (add a (add b c)) := by
  change ((a.p + b.p) + c.p) + (a.n + (b.n + c.n)) = (a.p + (b.p + c.p)) + ((a.n + b.n) + c.n)
  rw [Nat.add_assoc a.p b.p c.p, Nat.add_assoc a.n b.n c.n]

theorem add_zero (a : Z) : eq (add a zero) a := by
  change (a.p + 0) + a.n = a.p + (a.n + 0)
  rw [Nat.add_zero, Nat.add_zero]

theorem zero_add (a : Z) : eq (add zero a) a := by
  change (0 + a.p) + a.n = a.p + (0 + a.n)
  rw [Nat.zero_add, Nat.zero_add]

theorem add_neg_cancel (a : Z) : eq (add a (neg a)) zero := by
  change (a.p + a.n) + 0 = 0 + (a.n + a.p)
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem mul_comm (a b : Z) : eq (mul a b) (mul b a) := by
  change (a.p * b.p + a.n * b.n) + (b.p * a.n + b.n * a.p) =
         (b.p * a.p + b.n * a.n) + (a.p * b.n + a.n * b.p)
  rw [Nat.mul_comm a.p b.p, Nat.mul_comm a.n b.n, Nat.mul_comm a.p b.n, Nat.mul_comm a.n b.p,
      Nat.add_comm (b.n * a.p) (b.p * a.n)]

theorem mul_add (a b c : Z) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  change (a.p * (b.p + c.p) + a.n * (b.n + c.n)) + ((a.p * b.n + a.n * b.p) + (a.p * c.n + a.n * c.p)) =
         ((a.p * b.p + a.n * b.n) + (a.p * c.p + a.n * c.n)) + (a.p * (b.n + c.n) + a.n * (b.p + c.p))
  rw [Nat.mul_add a.p b.p c.p, Nat.mul_add a.n b.n c.n,
      Nat.mul_add a.p b.n c.n, Nat.mul_add a.n b.p c.p,
      nat_add4_swap (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n),
      nat_add4_swap (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]

theorem add_mul (a b c : Z) : eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eq_trans (mul_comm (add a b) c)
    (eq_trans (mul_add c a b) (eq_add (mul_comm c a) (mul_comm c b)))

theorem eq_mul_right {a b : Z} (c : Z) (h : eq a b) : eq (mul a c) (mul b c) := by
  change a.p + b.n = b.p + a.n at h
  change (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p) =
         (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p)
  have h1 : (a.p + b.n) * c.p = (b.p + a.n) * c.p := congrArg (· * c.p) h
  have h2 : (b.p + a.n) * c.n = (a.p + b.n) * c.n := congrArg (· * c.n) h.symm
  rw [nat_add_mul, nat_add_mul] at h1 h2
  have hsum := nat_add_congr h1 h2
  -- hsum: (a.p*c.p + b.n*c.p) + (b.p*c.n + a.n*c.n) = (b.p*c.p + a.n*c.p) + (a.p*c.n + b.n*c.n)
  have hl : (a.p * c.p + b.n * c.p) + (b.p * c.n + a.n * c.n) =
      (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p) := by
    rw [Nat.add_comm (b.p * c.n) (a.n * c.n),
        nat_add4_swap (a.p * c.p) (b.n * c.p) (a.n * c.n) (b.p * c.n),
        Nat.add_comm (b.n * c.p) (b.p * c.n)]
  have hr : (b.p * c.p + a.n * c.p) + (a.p * c.n + b.n * c.n) =
      (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p) := by
    rw [Nat.add_comm (a.p * c.n) (b.n * c.n),
        nat_add4_swap (b.p * c.p) (a.n * c.p) (b.n * c.n) (a.p * c.n),
        Nat.add_comm (a.n * c.p) (a.p * c.n)]
  rw [hl, hr] at hsum
  exact hsum

theorem eq_mul_left (c : Z) {a b : Z} (h : eq a b) : eq (mul c a) (mul c b) :=
  eq_trans (mul_comm c a) (eq_trans (eq_mul_right c h) (mul_comm b c))

theorem eq_mul {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (mul a c) (mul b d) :=
  eq_trans (eq_mul_right c h1) (eq_mul_left b h2)

theorem eq_sq {a b : Z} (h : eq a b) : eq (sq a) (sq b) := eq_mul h h

theorem mul_assoc (a b c : Z) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  change ((a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n) +
         (a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n)) =
         (a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p)) +
         ((a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p)
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
      nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
  have hp : (a.p * (b.p * c.p) + a.n * (b.n * c.p)) + (a.p * (b.n * c.n) + a.n * (b.p * c.n)) =
      (a.p * (b.p * c.p) + a.p * (b.n * c.n)) + (a.n * (b.p * c.n) + a.n * (b.n * c.p)) := by
    rw [nat_add4_swap, Nat.add_comm (a.n * (b.n * c.p)) (a.n * (b.p * c.n))]
  have hn : (a.p * (b.p * c.n) + a.n * (b.n * c.n)) + (a.p * (b.n * c.p) + a.n * (b.p * c.p)) =
      (a.p * (b.p * c.n) + a.p * (b.n * c.p)) + (a.n * (b.p * c.p) + a.n * (b.n * c.n)) := by
    rw [nat_add4_swap, Nat.add_comm (a.n * (b.n * c.n)) (a.n * (b.p * c.p))]
  rw [hp, hn]

theorem add4_swap (a b c d : Z) : eq (add (add a b) (add c d)) (add (add a c) (add b d)) := by
  change ((a.p + b.p) + (c.p + d.p)) + ((a.n + c.n) + (b.n + d.n)) =
         ((a.p + c.p) + (b.p + d.p)) + ((a.n + b.n) + (c.n + d.n))
  rw [nat_add4_swap a.p b.p c.p d.p, nat_add4_swap a.n b.n c.n d.n]

theorem add_self_eq_two_mul (a : Z) : eq (add a a) (mul (ofNat 2) a) := by
  change (a.p + a.p) + (2 * a.n + 0 * a.p) = (2 * a.p + 0 * a.n) + (a.n + a.n)
  rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
  have h2p : 2 * a.p = a.p + a.p := by
    rw [Nat.mul_comm]
    change (0 + a.p) + a.p = a.p + a.p
    rw [Nat.zero_add]
  have h2n : 2 * a.n = a.n + a.n := by
    rw [Nat.mul_comm]
    change (0 + a.n) + a.n = a.n + a.n
    rw [Nat.zero_add]
  rw [h2p, h2n]

theorem sq_nonneg (a : Z) : le zero (sq a) := by
  change 0 + (a.p * a.n + a.n * a.p) ≤ (a.p * a.p + a.n * a.n) + 0
  rw [Nat.zero_add, Nat.add_zero]
  match Nat.lt_or_ge a.p a.n with
  | Or.inl hlt =>
    obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le (Nat.le_of_lt hlt)
    rw [hd, nat_sq_shift_identity a.p d]
    exact Nat.le_add_right _ (d * d)
  | Or.inr hge =>
    obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le hge
    rw [hd, Nat.add_comm ((a.n + d) * (a.n + d)) (a.n * a.n),
        Nat.add_comm ((a.n + d) * a.n) (a.n * (a.n + d)),
        nat_sq_shift_identity a.n d]
    exact Nat.le_add_right _ (d * d)

theorem sq_eq_zero_iff (a : Z) : eq (sq a) zero ↔ eq a zero := by
  constructor
  · intro h
    change (a.p * a.p + a.n * a.n) + 0 = 0 + (a.p * a.n + a.n * a.p) at h
    rw [Nat.add_zero, Nat.zero_add] at h
    have hpn : a.p = a.n := nat_sq_eq_zero_of_diff_sq_zero h
    change a.p + 0 = 0 + a.n
    rw [Nat.add_zero, Nat.zero_add]
    exact hpn
  · intro h
    change a.p + 0 = 0 + a.n at h
    rw [Nat.add_zero, Nat.zero_add] at h
    change (a.p * a.p + a.n * a.n) + 0 = 0 + (a.p * a.n + a.n * a.p)
    rw [Nat.add_zero, Nat.zero_add, h]

theorem le_add_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (add a b) := by
  change 0 + a.n ≤ a.p + 0 at ha
  change 0 + b.n ≤ b.p + 0 at hb
  change 0 + (a.n + b.n) ≤ (a.p + b.p) + 0
  rw [Nat.zero_add, Nat.add_zero] at ha hb ⊢
  exact nat_add_le_add ha hb

theorem add_nonneg_eq_zero_left {a b : Z} (ha : le zero a) (hb : le zero b)
    (hsum : eq (add a b) zero) : eq a zero := by
  change 0 + a.n ≤ a.p + 0 at ha
  change 0 + b.n ≤ b.p + 0 at hb
  change (a.p + b.p) + 0 = 0 + (a.n + b.n) at hsum
  rw [Nat.zero_add, Nat.add_zero] at ha hb hsum
  have h1 : a.p + b.n ≤ a.p + b.p := by
    rw [Nat.add_comm a.p b.n, Nat.add_comm a.p b.p]
    exact nat_add_le_add_right hb a.p
  rw [hsum] at h1
  have h2 : a.p ≤ a.n := nat_le_of_add_le_add_right h1
  change a.p + 0 = 0 + a.n
  rw [Nat.add_zero, Nat.zero_add]
  exact Nat.le_antisymm h2 ha

theorem add_nonneg_eq_zero_right {a b : Z} (ha : le zero a) (hb : le zero b)
    (hsum : eq (add a b) zero) : eq b zero :=
  add_nonneg_eq_zero_left hb ha (eq_trans (add_comm b a) hsum)

theorem le_of_eq_left {a b c : Z} (hab : eq a b) (hbc : le b c) : le a c := by
  change a.p + b.n = b.p + a.n at hab
  change b.p + c.n ≤ c.p + b.n at hbc
  change a.p + c.n ≤ c.p + a.n
  have h1 : (a.p + c.n) + b.n = (b.p + a.n) + c.n := by
    rw [Nat.add_assoc, Nat.add_comm c.n b.n, ← Nat.add_assoc, hab]
  have h2 : (b.p + a.n) + c.n ≤ (c.p + b.n) + a.n := by
    have hre : (b.p + a.n) + c.n = (b.p + c.n) + a.n := by
      rw [Nat.add_assoc, Nat.add_comm a.n c.n, ← Nat.add_assoc]
    rw [hre]
    exact nat_add_le_add_right hbc a.n
  have h3 : (c.p + b.n) + a.n = (c.p + a.n) + b.n := by
    rw [Nat.add_assoc, Nat.add_comm b.n a.n, ← Nat.add_assoc]
  rw [h3] at h2
  rw [← h1] at h2
  exact nat_le_of_add_le_add_right h2

theorem le_of_eq_right {a b c : Z} (hab : le a b) (hbc : eq b c) : le a c := by
  change a.p + b.n ≤ b.p + a.n at hab
  change b.p + c.n = c.p + b.n at hbc
  change a.p + c.n ≤ c.p + a.n
  have h1 : (a.p + b.n) + c.n ≤ (b.p + a.n) + c.n := nat_add_le_add_right hab c.n
  have hl : (a.p + b.n) + c.n = (a.p + c.n) + b.n := by
    rw [Nat.add_assoc, Nat.add_comm b.n c.n, ← Nat.add_assoc]
  have hr : (b.p + a.n) + c.n = (c.p + a.n) + b.n := by
    rw [Nat.add_assoc, Nat.add_comm a.n c.n, ← Nat.add_assoc, hbc,
        Nat.add_assoc, Nat.add_comm b.n a.n, ← Nat.add_assoc]
  rw [hl, hr] at h1
  exact nat_le_of_add_le_add_right h1

theorem lt_of_eq_left {a b c : Z} (hab : eq a b) (hbc : lt b c) : lt a c := by
  change a.p + b.n = b.p + a.n at hab
  change b.p + c.n < c.p + b.n at hbc
  change a.p + c.n < c.p + a.n
  have h1 : (a.p + c.n) + b.n = (b.p + a.n) + c.n := by
    rw [Nat.add_assoc, Nat.add_comm c.n b.n, ← Nat.add_assoc, hab]
  have h2 : (b.p + a.n) + c.n < (c.p + b.n) + a.n := by
    have hre : (b.p + a.n) + c.n = (b.p + c.n) + a.n := by
      rw [Nat.add_assoc, Nat.add_comm a.n c.n, ← Nat.add_assoc]
    rw [hre]
    exact nat_add_lt_add_right hbc a.n
  have h3 : (c.p + b.n) + a.n = (c.p + a.n) + b.n := by
    rw [Nat.add_assoc, Nat.add_comm b.n a.n, ← Nat.add_assoc]
  rw [h3] at h2
  rw [← h1] at h2
  exact nat_lt_of_add_lt_add_right h2

theorem lt_of_eq_right {a b c : Z} (hab : lt a b) (hbc : eq b c) : lt a c := by
  change a.p + b.n < b.p + a.n at hab
  change b.p + c.n = c.p + b.n at hbc
  change a.p + c.n < c.p + a.n
  have h1 : (a.p + b.n) + c.n < (b.p + a.n) + c.n := nat_add_lt_add_right hab c.n
  have hl : (a.p + b.n) + c.n = (a.p + c.n) + b.n := by
    rw [Nat.add_assoc, Nat.add_comm b.n c.n, ← Nat.add_assoc]
  have hr : (b.p + a.n) + c.n = (c.p + a.n) + b.n := by
    rw [Nat.add_assoc, Nat.add_comm a.n c.n, ← Nat.add_assoc, hbc,
        Nat.add_assoc, Nat.add_comm b.n a.n, ← Nat.add_assoc]
  rw [hl, hr] at h1
  exact nat_lt_of_add_lt_add_right h1

theorem add_lt_left_iff (a d : Z) : lt (add a d) a ↔ lt d zero := by
  change (a.p + d.p) + a.n < a.p + (a.n + d.n) ↔ d.p + 0 < 0 + d.n
  rw [Nat.add_zero, Nat.zero_add]
  have hl : (a.p + d.p) + a.n = d.p + (a.p + a.n) := by
    rw [Nat.add_comm a.p d.p, Nat.add_assoc]
  have hr : a.p + (a.n + d.n) = d.n + (a.p + a.n) := by
    rw [← Nat.add_assoc, Nat.add_comm (a.p + a.n) d.n]
  rw [hl, hr]
  exact ⟨nat_lt_of_add_lt_add_right, fun h => nat_add_lt_add_right h (a.p + a.n)⟩

theorem add_sq_identity (a b : Z) :
    eq (sq (add a b)) (add (sq a) (add (mul (ofNat 2) (mul a b)) (sq b))) := by
  unfold sq
  have h1 : eq (mul (add a b) (add a b))
      (add (add (mul a a) (mul a b)) (add (mul b a) (mul b b))) :=
    eq_trans (add_mul a b (add a b)) (eq_add (mul_add a a b) (mul_add b a b))
  have h2 : eq (add (add (mul a a) (mul a b)) (add (mul b a) (mul b b)))
      (add (mul a a) (add (add (mul a b) (mul b a)) (mul b b))) :=
    eq_trans (add_assoc (mul a a) (mul a b) (add (mul b a) (mul b b)))
      (eq_add (eq_refl _) (eq_symm (add_assoc (mul a b) (mul b a) (mul b b))))
  have h3 : eq (add (mul a b) (mul b a)) (mul (ofNat 2) (mul a b)) :=
    eq_trans (eq_add (eq_refl _) (mul_comm b a)) (add_self_eq_two_mul (mul a b))
  exact eq_trans h1 (eq_trans h2 (eq_add (eq_refl _) (eq_add h3 (eq_refl _))))

theorem mul_pos_nat_lt_iff (a b : Z) (k : Nat) :
    lt (mul a (ofNat (k + 1))) (mul b (ofNat (k + 1))) ↔ lt a b := by
  change (a.p * (k + 1) + a.n * 0) + (b.p * 0 + b.n * (k + 1)) <
         (b.p * (k + 1) + b.n * 0) + (a.p * 0 + a.n * (k + 1)) ↔ a.p + b.n < b.p + a.n
  rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero,
      Nat.add_zero (a.p * (k + 1)), Nat.add_zero (b.p * (k + 1)),
      Nat.zero_add (b.n * (k + 1)), Nat.zero_add (a.n * (k + 1)),
      ← nat_add_mul a.p b.n (k + 1), ← nat_add_mul b.p a.n (k + 1)]
  exact ⟨nat_lt_of_mul_lt_mul_right, nat_mul_lt_mul_of_pos_right⟩

theorem mul_pos_nat_eq_iff (a b : Z) (k : Nat) :
    eq (mul a (ofNat (k + 1))) (mul b (ofNat (k + 1))) ↔ eq a b := by
  change (a.p * (k + 1) + a.n * 0) + (b.p * 0 + b.n * (k + 1)) =
         (b.p * (k + 1) + b.n * 0) + (a.p * 0 + a.n * (k + 1)) ↔ a.p + b.n = b.p + a.n
  rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero,
      Nat.add_zero (a.p * (k + 1)), Nat.add_zero (b.p * (k + 1)),
      Nat.zero_add (b.n * (k + 1)), Nat.zero_add (a.n * (k + 1)),
      ← nat_add_mul a.p b.n (k + 1), ← nat_add_mul b.p a.n (k + 1)]
  exact ⟨nat_mul_right_cancel, fun h => congrArg (· * (k + 1)) h⟩

theorem eq_mul_nat_pos_zero {a : Z} {k : Nat} (h : eq (mul a (ofNat (k + 1))) zero) : eq a zero := by
  have h0 : eq (mul zero (ofNat (k + 1))) zero := by
    change (0 * (k + 1) + 0 * 0) + 0 = 0 + (0 * 0 + 0 * (k + 1))
    rw [Nat.zero_mul, Nat.zero_mul]
  exact (mul_pos_nat_eq_iff a zero k).mp (eq_trans h (eq_symm h0))

end Z

/-- Constructive exact rational `num / (denPred + 1)` with structurally positive denominator. -/
structure Q where
  num : Z
  denPred : Nat
  deriving DecidableEq, Repr

namespace Q

def den (q : Q) : Z := Z.ofNat (q.denPred + 1)
def zero : Q := ⟨Z.zero, 0⟩
def ofZ (z : Z) : Q := ⟨z, 0⟩
def mkPos (num : Z) (denPred : Nat) : Q := ⟨num, denPred⟩

def add (a b : Q) : Q :=
  ⟨Z.add (Z.mul a.num (den b)) (Z.mul b.num (den a)),
   (a.denPred + 1) * (b.denPred + 1) - 1⟩

def mul (a b : Q) : Q :=
  ⟨Z.mul a.num b.num, (a.denPred + 1) * (b.denPred + 1) - 1⟩

def sq (a : Q) : Q := mul a a

def eq (a b : Q) : Prop := Z.eq (Z.mul a.num (den b)) (Z.mul b.num (den a))
def le (a b : Q) : Prop := Z.le (Z.mul a.num (den b)) (Z.mul b.num (den a))
def lt (a b : Q) : Prop := Z.lt (Z.mul a.num (den b)) (Z.mul b.num (den a))

private theorem nat_sub_one_add_one : ∀ {x : Nat}, 1 ≤ x → (x - 1) + 1 = x
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | _ + 1, _ => rfl

private theorem pos_prod_succ (m n : Nat) : ((m + 1) * (n + 1) - 1) + 1 = (m + 1) * (n + 1) := by
  have hpos : 1 ≤ (m + 1) * (n + 1) := by
    change 1 ≤ (m + 1) * n + (m + 1)
    exact Nat.succ_le_succ (Nat.zero_le _)
  exact nat_sub_one_add_one hpos

theorem den_mul_eq (a b : Q) :
    Z.eq (Z.ofNat (((a.denPred + 1) * (b.denPred + 1) - 1) + 1))
         (Z.mul (den a) (den b)) := by
  rw [pos_prod_succ]
  change ((a.denPred + 1) * (b.denPred + 1)) + ((a.denPred + 1) * 0 + 0 * (b.denPred + 1)) =
         ((a.denPred + 1) * (b.denPred + 1) + 0 * 0) + 0
  rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.add_zero]

theorem eq_zero_iff (a : Q) : eq a zero ↔ Z.eq a.num Z.zero := by
  unfold eq zero den
  have h1 : Z.eq (Z.mul a.num (Z.ofNat 1)) a.num := by
    change (a.num.p * 1 + a.num.n * 0) + a.num.n = a.num.p + (a.num.p * 0 + a.num.n * 1)
    rw [Nat.mul_one, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  have h2 : Z.eq (Z.mul Z.zero (Z.ofNat (a.denPred + 1))) Z.zero := by
    change (0 * (a.denPred + 1) + 0 * 0) + 0 = 0 + (0 * 0 + 0 * (a.denPred + 1))
    rw [Nat.zero_mul, Nat.zero_mul]
  exact ⟨fun h => Z.eq_trans (Z.eq_symm h1) (Z.eq_trans h h2),
         fun h => Z.eq_trans h1 (Z.eq_trans h (Z.eq_symm h2))⟩

theorem lt_zero_iff (a : Q) : lt a zero ↔ Z.lt a.num Z.zero := by
  unfold lt zero den
  have h1 : Z.eq (Z.mul a.num (Z.ofNat 1)) a.num := by
    change (a.num.p * 1 + a.num.n * 0) + a.num.n = a.num.p + (a.num.p * 0 + a.num.n * 1)
    rw [Nat.mul_one, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  have h2 : Z.eq (Z.mul Z.zero (Z.ofNat (a.denPred + 1))) Z.zero := by
    change (0 * (a.denPred + 1) + 0 * 0) + 0 = 0 + (0 * 0 + 0 * (a.denPred + 1))
    rw [Nat.zero_mul, Nat.zero_mul]
  exact ⟨fun h => Z.lt_of_eq_left (Z.eq_symm h1) (Z.lt_of_eq_right h h2),
         fun h => Z.lt_of_eq_left h1 (Z.lt_of_eq_right h (Z.eq_symm h2))⟩

theorem add_lt_left_iff (a d : Q) : lt (add a d) a ↔ lt d zero := by
  unfold lt add
  have hden := den_mul_eq a d
  have hr : Z.eq (Z.mul a.num (Z.ofNat (((a.denPred + 1) * (d.denPred + 1) - 1) + 1)))
                 (Z.mul (Z.mul a.num (den d)) (den a)) := by
    have hstep1 := Z.eq_mul_left a.num hden
    have hstep3 := Z.eq_mul_left a.num (Z.mul_comm (den a) (den d))
    have hstep4 := Z.eq_symm (Z.mul_assoc a.num (den d) (den a))
    exact Z.eq_trans hstep1 (Z.eq_trans hstep3 hstep4)
  have hzero : Z.eq (Z.mul Z.zero (den a)) Z.zero := by
    change (0 * (a.denPred + 1) + 0 * 0) + 0 = 0 + (0 * 0 + 0 * (a.denPred + 1))
    rw [Nat.zero_mul, Nat.zero_mul]
  constructor
  · intro h
    have h' : Z.lt (Z.mul (Z.add (Z.mul a.num (den d)) (Z.mul d.num (den a))) (den a))
                   (Z.mul (Z.mul a.num (den d)) (den a)) :=
      Z.lt_of_eq_right h hr
    have h'' : Z.lt (Z.add (Z.mul a.num (den d)) (Z.mul d.num (den a))) (Z.mul a.num (den d)) :=
      (Z.mul_pos_nat_lt_iff _ _ a.denPred).mp h'
    have h''' : Z.lt (Z.mul d.num (den a)) Z.zero :=
      (Z.add_lt_left_iff (Z.mul a.num (den d)) (Z.mul d.num (den a))).mp h''
    have hd : Z.lt d.num Z.zero :=
      (Z.mul_pos_nat_lt_iff d.num Z.zero a.denPred).mp (Z.lt_of_eq_right h''' (Z.eq_symm hzero))
    exact (lt_zero_iff d).mpr hd
  · intro h
    have hd : Z.lt d.num Z.zero := (lt_zero_iff d).mp h
    have h''' : Z.lt (Z.mul d.num (den a)) Z.zero :=
      Z.lt_of_eq_right ((Z.mul_pos_nat_lt_iff d.num Z.zero a.denPred).mpr hd) hzero
    have h'' : Z.lt (Z.add (Z.mul a.num (den d)) (Z.mul d.num (den a))) (Z.mul a.num (den d)) :=
      (Z.add_lt_left_iff (Z.mul a.num (den d)) (Z.mul d.num (den a))).mpr h'''
    have h' : Z.lt (Z.mul (Z.add (Z.mul a.num (den d)) (Z.mul d.num (den a))) (den a))
                   (Z.mul (Z.mul a.num (den d)) (den a)) :=
      (Z.mul_pos_nat_lt_iff _ _ a.denPred).mpr h''
    exact Z.lt_of_eq_right h' (Z.eq_symm hr)

end Q

end BraidCore
