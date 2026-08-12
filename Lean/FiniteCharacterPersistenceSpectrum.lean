import Std
import Lean.Elab.Tactic.Omega

open Finset
open scoped BigOperators

namespace FiniteCharacterPersistenceSpectrum

/-- Ferrers-area functional for a finite persistence profile. -/
def ferrersMassOn {ι : Type*} (s : Finset ι) (b : ι → Nat) (i : Nat) : Nat :=
  ∑ x in s, b x - i

/-- Pointwise second-difference identity for truncated natural subtraction. -/
theorem truncatedSub_midpoint (t i : Nat) (hi : 0 < i) :
    (t - (i - 1)) + (t - (i + 1)) =
      2 * (t - i) + (if t = i then 1 else 0) := by
  by_cases h : t = i
  · subst t
    simp
    omega
  · simp [h]
    omega

/-- The discrete second difference of Ferrers area is the exact multiplicity
histogram of the persistence profile. -/
theorem ferrersMassOn_midpoint_defect
    {ι : Type*} (s : Finset ι) (b : ι → Nat) (i : Nat) (hi : 0 < i) :
    ferrersMassOn s b (i - 1) + ferrersMassOn s b (i + 1) =
      2 * ferrersMassOn s b i + (s.filter fun x => b x = i).card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [ferrersMassOn]
  | @insert x s hx ih =>
      have hpoint := truncatedSub_midpoint (b x) i hi
      unfold ferrersMassOn at ih ⊢
      by_cases hxi : b x = i
      · simp [hx, hxi] at hpoint ⊢
        omega
      · simp [hx, hxi] at hpoint ⊢
        omega

/-- If every survivor multiplicity is even, every odd-index second difference
vanishes. -/
theorem ferrersMassOn_midpoint_of_even
    {ι : Type*} (s : Finset ι) (b : ι → Nat) (i : Nat) (hi : 0 < i)
    (hEven : ∀ x ∈ s, ∃ q : Nat, b x = 2 * q)
    (hOdd : ∃ q : Nat, i = 2 * q + 1) :
    ferrersMassOn s b (i - 1) + ferrersMassOn s b (i + 1) =
      2 * ferrersMassOn s b i := by
  classical
  have hfilter : s.filter (fun x => b x = i) = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro x hxfilter
    have hxs : x ∈ s := (Finset.mem_filter.mp hxfilter).1
    have hxi : b x = i := (Finset.mem_filter.mp hxfilter).2
    obtain ⟨u, hu⟩ := hEven x hxs
    obtain ⟨v, hv⟩ := hOdd
    omega
  rw [ferrersMassOn_midpoint_defect s b i hi]
  simp [hfilter]

/-- Complete finite-spectrum Ferrers area. -/
def ferrersMass {ι : Type*} [Fintype ι] (b : ι → Nat) (i : Nat) : Nat :=
  ∑ x, b x - i

/-- Global finite-spectrum second-difference inversion. -/
theorem ferrersMass_midpoint_defect
    {ι : Type*} [Fintype ι] (b : ι → Nat) (i : Nat) (hi : 0 < i) :
    ferrersMass b (i - 1) + ferrersMass b (i + 1) =
      2 * ferrersMass b i + (Finset.univ.filter fun x => b x = i).card := by
  simpa [ferrersMass, ferrersMassOn] using
    ferrersMassOn_midpoint_defect (Finset.univ : Finset ι) b i hi

/-- In the doubled/self-dual case, odd vertices of the finite-character
higher-Fitting polygon are exact midpoints of their even neighbors. -/
theorem ferrersMass_midpoint_of_even
    {ι : Type*} [Fintype ι] (b : ι → Nat) (i : Nat) (hi : 0 < i)
    (hEven : ∀ x, ∃ q : Nat, b x = 2 * q)
    (hOdd : ∃ q : Nat, i = 2 * q + 1) :
    ferrersMass b (i - 1) + ferrersMass b (i + 1) =
      2 * ferrersMass b i := by
  apply ferrersMassOn_midpoint_of_even (Finset.univ : Finset ι) b i hi
  · intro x _
    exact hEven x
  · exact hOdd

#print axioms truncatedSub_midpoint
#print axioms ferrersMassOn_midpoint_defect
#print axioms ferrersMassOn_midpoint_of_even
#print axioms ferrersMass_midpoint_defect
#print axioms ferrersMass_midpoint_of_even

end FiniteCharacterPersistenceSpectrum
