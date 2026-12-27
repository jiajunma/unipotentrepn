import CombUnipotent.Cartans.RealMatrixPacketCharacterInput

/-! # Distinct characters on a collection of real Cartans -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable.Atom
open Module Representation
open scoped Classical ComplexConjugate Real

variable {J : Type} (H : J → Type) [∀ t, Group (H t)]

abbrev Types := Σ t, H t →* ℂ
abbrev Functions := (t : J) → H t → ℂ

def character (x : Types H) : Functions H := Pi.single x.1 x.2

def synthesis (t : J) : ((H t →* ℂ) →₀ ℂ) →ₗ[ℂ] (H t → ℂ) :=
  Finsupp.linearCombination ℂ (fun χ ↦ ⇑χ)

def coefficient (x : Types H) : Functions H →ₗ[ℂ] ℂ :=
  (FunLike.evalLinearMap ℂ ((H x.1 →* ℂ) →₀ ℂ) x.2) ∘ₗ
    (synthesis H x.1).leftInverse ∘ₗ LinearMap.proj x.1

theorem synthesis_single (t : J) (χ : H t →* ℂ) :
    (synthesis H t).leftInverse χ = Finsupp.single χ 1 := by
  have h : Function.Injective (synthesis H t) := linearIndependent_monoidHom (H t) ℂ
  have e := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr h) (Finsupp.single χ 1)
  simpa [synthesis] using e

theorem coefficient_character (x y : Types H) :
    coefficient H x (character H y) = if y = x then 1 else 0 := by
  obtain ⟨i,χ⟩ := x
  obtain ⟨j,ψ⟩ := y
  change (synthesis H i).leftInverse (Pi.single (M := fun t ↦ H t → ℂ) j ψ i) χ = _
  by_cases h : i = j
  · subst j
    rw [Pi.single_eq_same,synthesis_single,Finsupp.single_apply]
    simp [eq_comm]
  · rw [Pi.single_eq_of_ne h,map_zero]
    simp [Ne.symm h]

theorem distinct_characters {I : Type} [Finite I] (f : I → Types H) (h : Function.Injective f) :
    LinearIndependent ℂ (character H ∘ f) := by
  let _ := Fintype.ofFinite I
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have he := congrArg (coefficient H (f i)) ha
  simp [map_sum,coefficient_character,h.eq_iff] at he
  exact he

end BMSZ.Counting.Cartans.OrbitTable.Atom
