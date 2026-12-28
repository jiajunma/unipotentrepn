import CombUnipotent.Theory.WavefrontTransport

/-! # Quadratic changes of model at a fixed group -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

open Symplectic

variable {A : InductionStep.ClassicalGroup} (d : A.CoverData)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (X →L[ℂ] X)} {ρ : A.G →* (Y →L[ℂ] Y)}
  {F : Layers A.V X}

/-- An equivalent realization, allowing a quadratic character.
The underlying compact characters need not agree. -/
def Quadratic (π : A.G →* (X →L[ℂ] X)) (ρ : A.G →* (Y →L[ℂ] Y)) : Prop :=
  ∃ χ : UnitaryCharacter A.G, (∀ g, χ.val g * χ.val g = 1) ∧
    ∃ e : X ≃L[ℂ] Y, ∀ g x, e (π g x) = χ.val g • ρ g (e x)

theorem Quadratic.of_equiv (e : X ≃L[ℂ] Y) (he : ∀ g x, e (π g x) = ρ g (e x)) :
    Quadratic π ρ :=
  ⟨.trivial A.G,fun _ ↦ one_mul _,e,fun g x ↦ (he g x).trans (one_smul ℂ _).symm⟩

theorem Quadratic.refl (π : A.G →* (X →L[ℂ] X)) : Quadratic π π :=
  of_equiv (ContinuousLinearEquiv.refl ℂ X) (fun _ _ ↦ rfl)

theorem Quadratic.of_det (δ : Bool) (e : X ≃L[ℂ] Y)
    (he : ∀ g x, e (π g x) = choice A δ g • ρ g (e x)) : Quadratic π ρ :=
  ⟨Weak.unit A δ,choice_square A δ,e,he⟩

theorem Quadratic.symm (h : Quadratic π ρ) : Quadratic ρ π := by
  obtain ⟨χ,hχ,e,he⟩ := h
  refine ⟨χ,hχ,e.symm,fun g y ↦ ?_⟩
  apply e.injective
  rw [e.apply_symm_apply,map_smul,he,e.apply_symm_apply,smul_smul,hχ,one_smul]

theorem Quadratic.image [ContinuousSMul ℂ X] (h : Quadratic π ρ)
    (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype π F) :
    ∃ M : Layers A.V Y, Layers.Good (A.native.paths d.finite) A.native.K.subtype ρ M ∧
      Nonempty (F.Gr ≃ₗ[Poly A.V] M.Gr) := by
  obtain ⟨χ,hχ,e,he⟩ := h
  have hp : (A.native.paths d.finite).Doubles := fun i t ↦
    ((A.native.axes d.finite).axis i).add t t
  apply image_filtration (π := χ.twist π) d (f.character hp χ.val hχ) e
  intro g x
  change e (χ.val g • π g x) = _
  rw [map_smul,he,smul_smul,hχ,one_smul]

end WavefrontRow
end BMSZ.Theory
