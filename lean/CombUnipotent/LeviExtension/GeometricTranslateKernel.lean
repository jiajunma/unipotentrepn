import CombUnipotent.LeviExtension.RegularOmegaIntertwine
import CombUnipotent.LeviExtension.GeometricTranslateEntry
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.GeometricRead
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Regular base change annihilates the geometric translate difference -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G S U Ω : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    {A : Subalgebra ℂ (G → ℂ)}

/-- Regular base change annihilates the geometric translate difference. -/
theorem geometric_translate_kernel
    (u : G → S ⊗[ℂ] End ℂ V) (c : S) (d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (x : Ω ⊗[ℂ] End ℂ V) (t : Ω)
    {B : Subalgebra ℂ (G → ℂ)} (χ : B →ₐ[ℂ] Ω)
    (T : G → End ℂ ↥F)
    (hT : ∀ m : ↥F, (fun g ↦ T g m) ∈ Effective.regular B ↥F)
    (R : G → End ℂ (End ℂ V))
    (hR : ∀ y : End ℂ V,
      (fun g ↦ R g y) ∈ Effective.regular B (End ℂ V))
    (he : ∀ (g : G) (l₀ : Coordinate V) (w : Ω ⊗[ℂ] ↥F),
      ((T g).baseChange Ω)
          (((sectionCoefficientAction u c d F h (some l₀)).baseChange Ω) w) =
        ((sectionCoefficientAction u c d F h
            (some (l₀.comp (R g)))).baseChange Ω)
          (((T g).baseChange Ω) w))
    (l : Coordinate V) (m : Ω ⊗[ℂ] ↥F) :
    ((sectionFibreRelations u c d F h x t).mkQ)
      (regularOperator (Ω := Ω) (G := G) (U := ↥F) (W := ↥F)
        (regularPointMap χ ↥F) T
        ((((sectionCoefficientAction u c d F h (some l)).baseChange Ω) m) -
          (read l (regularOperator (Ω := Ω) (G := G)
            (U := End ℂ V) (W := End ℂ V)
            (regularPointMap χ (End ℂ V)) R x)) • m)) = 0 := by
  classical
  have hmain :=
    regular_omega_intertwine (A := B) (M := ↥F) (Ω := Ω) (G := G)
      χ T hT R hR
      (sectionFibreRelations u c d F h x t).mkQ
      (geometricRead Ω l) x
      (((sectionCoefficientAction u c d F h (some l)).baseChange Ω) m) m
      (by
        intro g
        exact geometric_translate_entry u c d F h x t T R he g l m)
  have hread : ∀ y : Ω ⊗[ℂ] End ℂ V, geometricRead Ω l y = read l y := by
    intro y
    rfl
  rw [hread] at hmain
  exact hmain

end BMSZ.Theory.LeviExtension.CompactBase
