import CombUnipotent.Orbit.Eigenflag.EmptyBranch
import CombUnipotent.Orbit.Eigenflag.LocalBranchCount

/-! # Uniform count of central planes, formal branches and special multiplicity -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

open MvPolynomial

variable {τ : Type} {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {s : MvPolynomial τ ℂ}

open AdicCompletion
variable [Finite τ]

theorem empty_exceptional (hp : Partition o xs) (h₂ : second xs ≤ 0) :
    exceptional o 0 xs = false := by
  cases o
  · have he := first_pair (xs := xs) hp.parity
    rw [Nat.eq_zero_of_le_zero h₂] at he
    simp [exceptional,he]
  · simp [exceptional]

/-- Uniform complex calculation at any top matrix, using one
induction convention throughout, including k = 0. -/
theorem top_specialization {k : ℕ}
    (hp : Partition o xs) (h₂ : second xs ≤ k) (he : C.ε = if o then 1 else -1)
    (ht : T ∈ C.g) (hc : HasColumns T (glInduce o xs [k]))
    (hs : ∀ a, aeval (b a) s = a.2) :
    let m : ℕ := if exceptional o k xs then 2 else 1
    Nat.card (central_planes C T xs k) = m ∧
      (minimalPrimes (image_completion T xs k b)).ncard = m ∧
      special_length (image_class T xs k b s) m := by
  dsimp only
  by_cases hk : k = 0
  · subst k
    obtain ⟨hn,hu⟩ := empty_planes hp h₂ ht hc
    simp only [empty_exceptional hp h₂,Bool.false_eq_true,ite_false,Nat.cast_one]
    exact ⟨Nat.card_eq_one_iff_unique.mpr ⟨hu,hn⟩,empty_special_length hp h₂ ht hc hs⟩
  · have hk' := Nat.pos_of_ne_zero hk
    have hc' : HasColumns T (induce o k xs) :=
      fun i ↦ (hc i).trans (diagram_ranks (glInduce_zero hp hk' h₂) i)
    refine ⟨(Nat.card_coe_set_eq {P | admissible C T xs k P}).trans
        (top_flag_count hp hk' h₂ he ht hc'),local_branch_count b hp hk' h₂ he ht hc',?_⟩
    simpa only [apply_ite Nat.cast,Nat.cast_ofNat,Nat.cast_one] using
      local_special_length b hp hk' h₂ he ht hc' hs

end BMSZ.Orbit.Eigenflag
