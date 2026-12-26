import CombUnipotent.Specht.EvenAverage
import CombUnipotent.CountingProof.CartanTransport

/-! # Direct induction and restriction of full induction in type D* -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired

variable {G K V : Type} [Group G] [Group K] [AddCommGroup V] [Module ℂ V]
  {H : Subgroup G} {χ : G →* ℂ} {φ : K →* G} (ψ : K →* ℂ)
  (σ : Representation ℂ G V)

theorem twist_mult_of_trivial (h : ∀ k, χ (φ k) = 1) :
    inducedMultiplicity φ ψ (twist χ σ) = inducedMultiplicity φ ψ σ := by
  have he : (twist χ σ).comp φ = σ.comp φ := by
    apply MonoidHom.ext
    intro k
    change χ (φ k) • σ (φ k) = σ (φ k)
    rw [h,one_smul]
  rw [inducedMultiplicity_eq,inducedMultiplicity_eq,he]

variable [Finite G] [FiniteDimensional ℂ V]

theorem Cut.doubled (cut : Cut H χ) (h : ∀ k, φ k ∈ H) :
    restricted H φ ψ σ = 2 * inducedMultiplicity φ ψ σ := by
  rw [cut.restriction,twist_mult_of_trivial _ _ (fun k ↦ (cut.mem _).mp (h k)),two_mul]

omit [Finite G] in
theorem conjugate_induction [Finite K] (a : G) (ι : K →* H)
    (he : ∀ k, (ι k).val = a * φ k * a⁻¹) :
    inducedMultiplicity ι ψ (σ.comp H.subtype) = inducedMultiplicity φ ψ σ := by
  let := Fintype.ofFinite K
  apply Nat.cast_injective (R := ℂ)
  rw [mult_avg,mult_avg]
  refine congrArg (average _) (funext fun k ↦ ?_)
  change σ.character (ι k).val * _ = _
  rw [he,char_conj]

variable {I W : Type} [Fintype I] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (Perm I) W) [ρ.IsIrreducible]

/-- Proposition 8.1 applied to the whole diagonal restriction, including rank zero. -/
theorem direct_Dstar :
    inducedMultiplicity (intoStar I) eta ((action ρ ρ).comp (even _).subtype) = 1 :=
  (conjugate_induction (φ := (Paired.H I).subtype) eta (action ρ ρ) (alternate I) _
    (fun _ ↦ rfl)).trans eta_equal

/-- The full induction printed on page 59 gives two copies in every positive rank. -/
theorem printed_Dstar [Nonempty I] :
    restricted (even _) (Paired.H I).subtype eta (action ρ ρ) = 2 := by
  rw [(signed_cut _).doubled _ _ (fun k ↦ H_le k.prop),eta_equal,mul_one]

end BMSZ.Counting.Wreath
