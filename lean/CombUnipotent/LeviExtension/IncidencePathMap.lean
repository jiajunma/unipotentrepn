import CombUnipotent.Analysis.IntegralPolarCover
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations

/-! # The ambient action on the middle summand determines hE.mid pointwise -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open ClassicalSpace ClassicalSpace.PolarOrbit Levi

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {xs : DualPart} {Z : Module.End ℂ V} {a : ℂ}
    {y : Module.End ℂ (middle Q E)}

/-- The ambient action on the middle summand determines hE.mid pointwise. -/
theorem incidence_path_map (ht : Z ∈ Q.g) (hi : ∀ x ∈ E, Z x ∈ E) (hmid : ∀ x : middle Q E, Z x = (y x : V)) : hE.mid ht hi = y := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hdE : Z (x : V) - (hE.mid ht hi x : V) ∈ E :=
    hE.mid_mod ht hi x
  have hdM : Z (x : V) - (hE.mid ht hi x : V) ∈ middle Q E := by
    rw [hmid x]
    exact (middle Q E).sub_mem (y x).property (hE.mid ht hi x).property
  have hzero : Z (x : V) - (hE.mid ht hi x : V) = 0 :=
    Submodule.disjoint_def.mp hE.middle_disjoint _ hdE hdM
  have hZ := sub_eq_zero.mp hzero
  exact hZ.symm.trans (hmid x)

end BMSZ.Theory.LeviExtension.CompactBase
