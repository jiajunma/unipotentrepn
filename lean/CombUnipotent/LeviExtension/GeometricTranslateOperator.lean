import CombUnipotent.LeviExtension.GeometricTranslateInclusion
import CombUnipotent.LeviExtension.GeometricTranslateRelation
import CombUnipotent.LeviExtension.GeometricTranslateKernel
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Regular translation preserves the fibre relation submodule -/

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

/-- Regular translation preserves the fibre relation submodule. -/
theorem geometric_translate_operator
    (u : G → S ⊗[ℂ] End ℂ V) (c d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (x : Ω ⊗[ℂ] End ℂ V) (t : Ω)
    {B : Subalgebra ℂ (G → ℂ)} (χ : B →ₐ[ℂ] Ω)
    (T : G → End ℂ ↥F)
    (hT : ∀ m : ↥F, (fun g ↦ T g m) ∈ regular B ↥F)
    (R : G → End ℂ (End ℂ V))
    (hR : ∀ y : End ℂ V, (fun g ↦ R g y) ∈ regular B (End ℂ V))
    (hp : ∀ (g : G) (m : Ω ⊗[ℂ] ↥F),
      ((T g).baseChange Ω) (((sectionCoefficientAction u c d F h none).baseChange Ω) m) =
        ((sectionCoefficientAction u c d F h none).baseChange Ω) (((T g).baseChange Ω) m))
    (he : ∀ (g : G) (l : Coordinate V) (m : Ω ⊗[ℂ] ↥F),
      ((T g).baseChange Ω) (((sectionCoefficientAction u c d F h (some l)).baseChange Ω) m) =
        ((sectionCoefficientAction u c d F h (some (l.comp (R g)))).baseChange Ω) (((T g).baseChange Ω) m)) :
    (sectionFibreRelations u c d F h
      ((regularOperator (Ω := Ω) (G := G) (U := End ℂ V) (W := End ℂ V) (regularPointMap χ (End ℂ V)) R) x) t).map
        (regularOperator (Ω := Ω) (G := G) (U := ↥F) (W := ↥F) (regularPointMap χ ↥F) T) ≤
      sectionFibreRelations u c d F h x t := by
  apply geometric_translate_inclusion u c d F h x t
    ((regularOperator (Ω := Ω) (G := G) (U := End ℂ V) (W := End ℂ V)
      (regularPointMap χ (End ℂ V)) R) x)
    (regularOperator (Ω := Ω) (G := G) (U := ↥F) (W := ↥F)
      (regularPointMap χ ↥F) T)
  · intro m
    exact geometric_translate_relation u c d F h x t χ T hT hp m
  · intro l m
    exact geometric_translate_kernel u c d F h x t χ T hT R hR he l m

end BMSZ.Theory.LeviExtension.CompactBase
