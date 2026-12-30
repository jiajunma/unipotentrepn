import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.SectionPointEntry
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.GeometricRead
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Translate the selected entry using pointwise intertwining -/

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

/-- Translate the selected entry using pointwise intertwining. -/
theorem geometric_translate_entry
    (u : G → S ⊗[ℂ] End ℂ V) (c d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (x : Ω ⊗[ℂ] End ℂ V) (t : Ω)
    (T : G → End ℂ ↥F) (R : G → End ℂ (End ℂ V))
    (he : ∀ (g' : G) (l' : Dual ℂ (End ℂ V)) (m' : Ω ⊗[ℂ] ↥F),
      ((T g').baseChange Ω) (((sectionCoefficientAction u c d F h (some l')).baseChange Ω) m') =
        ((sectionCoefficientAction u c d F h (some (l'.comp (R g')))).baseChange Ω)
          (((T g').baseChange Ω) m'))
    (g : G) (l : Dual ℂ (End ℂ V)) (m : Ω ⊗[ℂ] ↥F) :
    (sectionFibreRelations u c d F h x t).mkQ
        (((T g).baseChange Ω) (((sectionCoefficientAction u c d F h (some l)).baseChange Ω) m)) =
      geometricRead Ω l ((R g).baseChange Ω x) •
        (sectionFibreRelations u c d F h x t).mkQ (((T g).baseChange Ω) m) := by
  have h1 := congrArg
    (fun z : Ω ⊗[ℂ] ↥F => (sectionFibreRelations u c d F h x t).mkQ z)
    (he g l m)
  refine h1.trans ?_
  rw [section_point_entry u c d F h x t (l.comp (R g))
    (((T g).baseChange Ω) m)]
  rw [← geometric_read_base_change (R g) l x]

end BMSZ.Theory.LeviExtension.CompactBase
