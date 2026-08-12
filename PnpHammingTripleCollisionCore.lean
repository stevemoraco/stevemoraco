/-
P versus NP braid — Hamming/triple collision logical core
Date: 2026-08-12

Status: FORMAL HELPER CORE ONLY.

This file formalizes the exact semantic implication used by
PNP_HAMMING_TAP_AND_LINEAR_SIDE_TRIPLE_HARDCORE_2026-08-12.md:
if a decoder accepts every unit summary and a negative triple has exactly the
same summary as a unit, then the decoder must accept that triple.  It also
formalizes the indexed/four-collision and seedwise one-sided variants, and the
abstract pair-sum-collision bridge.

It does NOT formalize:
* the Hamming four-set incidence count;
* the Cauchy--Schwarz/Sidon estimates;
* the Hamming transform gate count;
* a reduction from arbitrary low-surplus B_2 circuits to linear sketches;
* a circuit lower bound;
* P != NP or P = NP.

No custom axioms are declared.  There is no `sorry`, `admit`, or `sorryAx`.
-/

set_option autoImplicit false

universe u v w x

namespace PnpHammingTripleCollisionCore

/-- A decoder is complete for a family of unit summaries. -/
def Complete
    {ι : Type u} {σ : Type v}
    (accept : σ → Bool)
    (unitSummary : ι → σ) : Prop :=
  ∀ i, accept (unitSummary i) = true

/-- Exact summary collision with an accepted unit forces acceptance. -/
theorem collision_forces_acceptance
    {ι : Type u} {τ : Type v} {σ : Type w}
    (accept : σ → Bool)
    (unitSummary : ι → σ)
    (tripleSummary : τ → σ)
    (hComplete : Complete accept unitSummary)
    {i : ι} {t : τ}
    (hCollision : tripleSummary t = unitSummary i) :
    accept (tripleSummary t) = true := by
  rw [hCollision]
  exact hComplete i

/-- Any indexed family of exact unit/triple collisions is forced accepted. -/
theorem indexed_collisions_force_acceptance
    {κ : Type u} {ι : Type v} {τ : Type w} {σ : Type x}
    (accept : σ → Bool)
    (unitSummary : ι → σ)
    (tripleSummary : τ → σ)
    (hComplete : Complete accept unitSummary)
    (unitAt : κ → ι)
    (tripleAt : κ → τ)
    (hCollision :
      ∀ j, tripleSummary (tripleAt j) = unitSummary (unitAt j)) :
    ∀ j, accept (tripleSummary (tripleAt j)) = true := by
  intro j
  exact collision_forces_acceptance
    accept unitSummary tripleSummary hComplete (hCollision j)

/--
If equality of two pair codes algebraically produces equality between a triple
summary and a unit summary, then every such pair-code collision forces a false
positive for a unit-complete decoder.
-/
theorem pair_collision_forces_acceptance
    {α : Type u} {ρ : Type v} {σ : Type w}
    (accept : σ → Bool)
    (unitSummary : α → σ)
    (tripleSummary : α → α → α → σ)
    (pairCode : α → α → ρ)
    (hComplete : Complete accept unitSummary)
    (hBridge :
      ∀ a b c z,
        pairCode a b = pairCode c z →
        tripleSummary a b c = unitSummary z)
    {a b c z : α}
    (hPairCollision : pairCode a b = pairCode c z) :
    accept (tripleSummary a b c) = true := by
  exact collision_forces_acceptance
    accept unitSummary (fun p : α × α × α =>
      tripleSummary p.1 p.2.1 p.2.2)
    hComplete
    (i := z)
    (t := (a, b, c))
    (hBridge a b c z hPairCollision)

/--
Seedwise one-sided completeness preserves the collision implication for every
deterministic seed, hence also before averaging a probabilistic mixture.
-/
theorem seedwise_collision_forces_acceptance
    {Seed : Type u} {ι : Type v} {τ : Type w} {σ : Type x}
    (accept : Seed → σ → Bool)
    (unitSummary : ι → σ)
    (tripleSummary : τ → σ)
    (hComplete : ∀ seed, Complete (accept seed) unitSummary)
    {i : ι} {t : τ}
    (hCollision : tripleSummary t = unitSummary i) :
    ∀ seed, accept seed (tripleSummary t) = true := by
  intro seed
  exact collision_forces_acceptance
    (accept seed) unitSummary tripleSummary (hComplete seed) hCollision

#print axioms collision_forces_acceptance
#print axioms indexed_collisions_force_acceptance
#print axioms pair_collision_forces_acceptance
#print axioms seedwise_collision_forces_acceptance

end PnpHammingTripleCollisionCore
