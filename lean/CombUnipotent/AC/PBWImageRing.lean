import CombUnipotent.AC.ReesGeneration
import CombUnipotent.Annihilator.ImageGraded

/-! # The Rees quotient of the actual filtered image -/

noncomputable section

namespace BMSZ.AC.Saturation.PBWImage
open Module Counting.Continuation AV Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open scoped Classical

variable {R A : Type} [Ring R] [Algebra ℂ R] [Ring A] [Algebra ℂ A]
  (B : Filtered R) (φ : R →ₐ[ℂ] A)

/-- The subspace used for the quotient word filtration. -/
def letters : Submodule ℂ A := B.V.map φ.toLinearMap

theorem levels (n : ℕ) :
    (Image.levels B φ).space (n+1) = Rees.words (letters B φ) n := by
  change (B.V ^ n).map φ.toLinearMap = B.V.map φ.toLinearMap ^ n
  rw [Submodule.map_pow]

theorem finite : (letters B φ).FG := B.fg.map _

theorem unit : 1 ≤ letters B φ := by
  rw [Submodule.one_le]
  exact ⟨1,Submodule.one_le.mp B.unit,map_one φ⟩

theorem bracket : ∀ x ∈ letters B φ, ∀ y ∈ letters B φ, x*y-y*x ∈ letters B φ := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  refine ⟨_,B.commutator _ hx _ hy,?_⟩
  simp only [AlgHom.toLinearMap_apply,map_sub,map_mul]

theorem covers (hφ : Function.Surjective φ) (x : A) : ∃ n, x ∈ Rees.words (letters B φ) n := by
  obtain ⟨y,rfl⟩ := hφ x
  obtain ⟨n,hy⟩ := exhaustive B y
  exact ⟨n,by rw [← levels]; exact ⟨y,hy,rfl⟩⟩

abbrev FilteredRing := Rees.ring (Rees.words (letters B φ))

abbrev Fibre := Rees.Reduction (Rees.words (letters B φ)) (Rees.increasing _ (unit B φ))

@[instance_reducible] def commRing : CommRing (Fibre B φ) :=
  Rees.fibreRing _ (unit B φ) (bracket B φ)

abbrev reduce : FilteredRing B φ →ₐ[ℂ] Fibre B φ := Rees.quotient _ _

theorem finite_type : Algebra.FiniteType ℂ (Fibre B φ) :=
  Rees.finite_type _ (unit B φ) (bracket B φ) (finite B φ)

theorem noetherian :
    IsNoetherianRing (FilteredRing B φ) ∧ IsNoetherianRing (FilteredRing B φ)ᵐᵒᵖ :=
  Rees.noetherian _ (unit B φ) (bracket B φ) (finite B φ)

/-- Send a degree-one generator to its class on the quotient. -/
def first : B.V →ₗ[ℂ] letters B φ :=
  (φ.toLinearMap.comp B.V.subtype).codRestrict _ fun x ↦ ⟨x.val,x.prop,rfl⟩

theorem first_onto : Function.Surjective (first B φ) := by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

def generator : B.V →ₗ[ℂ] FilteredRing B φ :=
  (Rees.letter (letters B φ)).comp (first B φ)

def principal : B.V →ₗ[ℂ] Fibre B φ :=
  (reduce B φ).toLinearMap.comp (generator B φ)

theorem principal_one : principal B φ ⟨1,Submodule.one_le.mp B.unit⟩ = 0 := by
  have he : first B φ ⟨1,Submodule.one_le.mp B.unit⟩ =
      ⟨1,Submodule.one_le.mp (unit B φ)⟩ := Subtype.ext (map_one φ)
  change Rees.principal _ (unit B φ) (first B φ _) = _
  rw [he,Rees.principal_one]

end BMSZ.AC.Saturation.PBWImage
