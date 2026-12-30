import CombUnipotent.LeviExtension.EffectiveOrbit
import CombUnipotent.LeviExtension.WittMiddleConjugate

/-! # Every coordinate gives the desired linear-form identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

open Analysis.SectionTen.Moment
open scoped TensorProduct
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Every coordinate gives the desired linear-form identity. -/
theorem witt_middle_coordinate
    (g : V ≃ₗ[ℂ] V)
    (hg : g ∈ Q.complexK)
    (he : E.map g.toLinearMap = E)
    (r : middle Q E ≃ₗ[ℂ] middle Q E)
    (hr : ∀ x : middle Q E, (r x : V) = g x)
    (m : Coordinate V) :
    (m.comp g.conj.toLinearMap).comp (middleLift hE) =
      (m.comp (middleLift hE)).comp r.conj.toLinearMap := by
  ext y
  change m (g.conj (middleLift hE y)) = m (middleLift hE (r.conj y))
  exact congrArg m (witt_middle_conjugate hE g hg he r hr y)

end BMSZ.Theory.LeviExtension.CompactBase
