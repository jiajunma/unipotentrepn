import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Reading after the induced action is precomposition of the coordinate with R g -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G S : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)

/-- Reading after the induced action is precomposition of the coordinate with R g. -/
theorem geometric_read_act {V G S : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q) (g : G) (l : Coordinate V)
    (z : S ⊗[ℂ] End ℂ V) :
    read l (act S ((s.rep g).conjAlgEquiv ℂ) z) =
      read (l.comp ((s.rep g).conj.toLinearMap)) z := by
  induction z using TensorProduct.induction_on with
  | zero =>
      have hact :
          act S ((s.rep g).conjAlgEquiv ℂ)
            (0 : S ⊗[ℂ] End ℂ V) = 0 := by
        simp only [Effective.act, map_zero]
      rw [hact]
      simp only [map_zero]
  | tmul b x =>
      simp only [act_pure, read_pure, LinearMap.comp_apply]
      rfl
  | add u v hu hv =>
      have hact :
          act S ((s.rep g).conjAlgEquiv ℂ) (u + v) =
            act S ((s.rep g).conjAlgEquiv ℂ) u +
              act S ((s.rep g).conjAlgEquiv ℂ) v := by
        simp only [Effective.act, map_add]
      rw [hact]
      simp only [map_add, hu, hv]

end BMSZ.Theory.LeviExtension.CompactBase
