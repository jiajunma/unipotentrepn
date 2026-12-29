import CombUnipotent.Homogeneous.CoverFunctions

/-! # Lifting the matrix part of a character to the compact cover -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
variable {χ : coverRing s →ₐ[ℂ] ℂ} {L : Module.End ℂ V}

variable [FiniteDimensional ℂ V]

theorem matrix_injective (h : VectorValue χ (fun g ↦ (s.rep g).toLinearMap) L) :
    Function.Injective L := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply C.nondegenerate.1
  intro y
  rw [← form_at_character h x y,hx,LinearMap.BilinForm.zero_left]

/-- The abstract matrix character is a point of the complex isometry group
centralizing L. Surjectivity of the given covering map supplies a lift. -/
theorem matrix_lift (h : VectorValue χ (fun g ↦ (s.rep g).toLinearMap) L) :
    ∃ g : G, (s.rep g).toLinearMap = L := by
  have hi := matrix_injective h
  let E := LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  have he : E ∈ C.complexK := ⟨form_at_character h,cartan_at_character h⟩
  obtain ⟨g,hg⟩ := s.onto E he
  exact ⟨g,by rw [hg]; rfl⟩

theorem character_rep (χ : coverRing s →ₐ[ℂ] ℂ) :
    ∃ g : G, VectorValue χ (fun u ↦ (s.rep u).toLinearMap) (s.rep g).toLinearMap := by
  obtain ⟨T,hT⟩ := (matrix_polynomial s).at_character χ
  obtain ⟨g,rfl⟩ := matrix_lift hT
  exact ⟨g,hT⟩

end BMSZ.Homogeneous
