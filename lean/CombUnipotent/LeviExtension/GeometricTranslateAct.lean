import CombUnipotent.LeviExtension.EffectiveWitt

/-! # The action intertwines composition of covering-group elements with composition of the induced conjugation actions -/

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

/-- The action intertwines composition of covering-group elements with composition of the induced conjugation actions. -/
theorem geometric_translate_act {V G S : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ V] {Q : ClassicalSpace V}
    (s : Cover G Q) (g k : G) (z : S ⊗[ℂ] End ℂ V) :
    act S ((s.rep (g * k)).conjAlgEquiv ℂ) z =
      act S ((s.rep g).conjAlgEquiv ℂ) (act S ((s.rep k).conjAlgEquiv ℂ) z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      simp only [map_zero]
  | tmul b x =>
      simp only [act_pure]
      apply congrArg (fun y : End ℂ V => b ⊗ₜ[ℂ] y)
      apply LinearMap.ext
      intro v
      change (s.rep (g * k)) (x ((s.rep (g * k)).symm v)) =
        (s.rep g) ((s.rep k) (x ((s.rep k).symm ((s.rep g).symm v))))
      simp [map_mul]
      rfl
  | add u v hu hv =>
      rw [map_add, map_add, map_add, hu, hv]

end BMSZ.Theory.LeviExtension.CompactBase
