/-
  BraidCore.DagBlindness — Formal Proof of DAG Blindness to Cyclic Retrodiction
  (Pure-Init Lean 4.36.0, literal [] axioms).

  Any relation admitting a strict topological ranking tau : V -> Nat
  (forall u v, R u v -> tau u < tau v) admits ZERO directed cycles of length k >= 1.
  Conversely, an explicit 3-node retrodictive refinement loop admits a 3-cycle and
  hence cannot be embedded into any DAG without node duplication.
-/

namespace BraidCore

/-- A strict topological ranking of a directed graph relation `R`. -/
def StrictRanking {α : Type} (R : α → α → Prop) (τ : α → Nat) : Prop :=
  ∀ u v, R u v → τ u < τ v

/-- Existence of a strict topological ranking (DAG property). -/
def HasStrictRanking {α : Type} (R : α → α → Prop) : Prop :=
  ∃ τ : α → Nat, StrictRanking R τ

/-- Directed path of exact edge length `k >= 1` in relation `R`. -/
inductive DirectedPath {α : Type} (R : α → α → Prop) : Nat → α → α → Prop where
  | single {u v : α} : R u v → DirectedPath R 1 u v
  | step {k : Nat} {u w v : α} : R u w → DirectedPath R k w v → DirectedPath R (k + 1) u v

private theorem nat_add_le_right {x y : Nat} (h : x ≤ y) : ∀ k, x + k ≤ y + k
  | 0 => h
  | k + 1 => Nat.succ_le_succ (nat_add_le_right h k)

private theorem nat_add_le_of_lt_and_le {a b c k : Nat} (h1 : a < b) (h2 : b + k ≤ c) :
    a + (k + 1) ≤ c := by
  have h3 : (a + 1) + k ≤ b + k := nat_add_le_right h1 k
  have hre : a + (k + 1) = (a + 1) + k := by
    rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
  rw [hre]
  exact Nat.le_trans h3 h2

/-- Every directed path of length `k >= 1` strictly increases rank by at least `k`. -/
theorem path_strict_rank_increase {α : Type} {R : α → α → Prop} {τ : α → Nat}
    (hRank : StrictRanking R τ) :
    ∀ {k : Nat} {u v : α}, DirectedPath R k u v → τ u + k ≤ τ v
  | _, _, _, DirectedPath.single huv => hRank _ _ huv
  | _, _, _, DirectedPath.step huw hp =>
    nat_add_le_of_lt_and_le (hRank _ _ huw) (path_strict_rank_increase hRank hp)

/-- Main Theorem 1: A DAG admitting a strict topological ranking admits ZERO
    directed cycles of any length `k >= 1`. -/
theorem dag_no_nontrivial_cycle {α : Type} {R : α → α → Prop}
    (hDag : HasStrictRanking R) (k : Nat) (hk : 1 ≤ k) (u : α) :
    ¬ DirectedPath R k u u := by
  intro hCycle
  obtain ⟨τ, hRank⟩ := hDag
  have hInc : τ u + k ≤ τ u := path_strict_rank_increase hRank hCycle
  have h0 : 1 + τ u ≤ k + τ u := nat_add_le_right hk (τ u)
  rw [Nat.add_comm 1 (τ u), Nat.add_comm k (τ u)] at h0
  have hLt : τ u < τ u := Nat.le_trans h0 hInc
  exact Nat.lt_irrefl (τ u) hLt

/-- Corollary: A DAG cannot represent a self-refinement fixed-point loop. -/
theorem dag_no_self_loop {α : Type} {R : α → α → Prop} (hDag : HasStrictRanking R) (u : α) :
    ¬ R u u :=
  fun h => dag_no_nontrivial_cycle hDag 1 (Nat.le_refl 1) u (DirectedPath.single h)

/-- Corollary: A DAG cannot represent a bidirectional duality `R u v ∧ R v u`. -/
theorem dag_no_mutual_duality {α : Type} {R : α → α → Prop} (hDag : HasStrictRanking R)
    (u v : α) (huv : R u v) (hvu : R v u) : False :=
  dag_no_nontrivial_cycle hDag 2 (Nat.succ_le_succ (Nat.zero_le 1)) u
    (DirectedPath.step huv (DirectedPath.single hvu))

/-- Corollary: A DAG cannot represent a 3-node retrodictive feedback cycle. -/
theorem dag_no_three_cycle {α : Type} {R : α → α → Prop} (hDag : HasStrictRanking R)
    (a b c : α) (hab : R a b) (hbc : R b c) (hca : R c a) : False :=
  dag_no_nontrivial_cycle hDag 3 (Nat.succ_le_succ (Nat.zero_le 2)) a
    (DirectedPath.step hab (DirectedPath.step hbc (DirectedPath.single hca)))

/-- Concrete 3-stage retrodictive loop: Hypothesis -> Refutation -> Tightening -> Hypothesis. -/
inductive RetroNode where
  | hypothesis
  | refutation
  | tightening
  deriving DecidableEq, Repr

inductive RetroCycle : RetroNode → RetroNode → Prop where
  | hyp_to_ref : RetroCycle RetroNode.hypothesis RetroNode.refutation
  | ref_to_tig : RetroCycle RetroNode.refutation RetroNode.tightening
  | tig_to_hyp : RetroCycle RetroNode.tightening RetroNode.hypothesis

theorem retro_cycle_witness : DirectedPath RetroCycle 3 RetroNode.hypothesis RetroNode.hypothesis :=
  DirectedPath.step RetroCycle.hyp_to_ref
    (DirectedPath.step RetroCycle.ref_to_tig
      (DirectedPath.single RetroCycle.tig_to_hyp))

/-- Constructive separation: the concrete 3-stage retrodictive loop admits NO strict
    topological ranking (cannot live natively in a flat DAG). -/
theorem cyclic_retrodiction_not_dag : ¬ HasStrictRanking RetroCycle :=
  fun hDag => dag_no_nontrivial_cycle hDag 3 (Nat.succ_le_succ (Nat.zero_le 2))
    RetroNode.hypothesis retro_cycle_witness

end BraidCore
