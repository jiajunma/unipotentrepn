import CombUnipotent.AC.ReesSliceAction
import CombUnipotent.AC.ReesSliceSupport
import CombUnipotent.AC.ReesRationalDomain
import CombUnipotent.AC.ReesCycleValue
import CombUnipotent.AC.SliceModules
import CombUnipotent.AC.Regular

/-! # From a closed orbit bound to the full cycle domain
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.Orbit.Levi BMSZ.AC.Orbit Cycle Cayley.KS
open scoped Fibres

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    {R : Type} [Ring R] [Algebra ℂ R] (ι : Affine.RingOf Q →ₐ[ℂ] R)
    (X : ModuleCat.{0} R)
variable {G : Type} [Group G] (s : Cover G Q) (u : G →* Rˣ)
    (hc : ∀ g a, ι (Affine.action s g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))
variable [FiniteDimensional ℂ V] {xs : DualPart}

include hc in
theorem valid_on_support (hf : finiteOver ι X) (hr : rationalDomain s u X)
    (hb : symbolSupport ι X ⊆ shapeClosure Q xs) :
    validAt (ambient ι) u (Mixed.classes s xs) X := by
  let := Module.compHom X (algebraMap ℂ R)
  let := Module.compHom X ι.toRingHom
  let := Module.compHom X (ambient ι)
  let : IsScalarTower ℂ (Poly V) X := complex_tower ι X
  let : IsScalarTower (Poly V) (Affine.RingOf Q) X := slice_tower ι X
  have : Module.Finite (Poly V) X := (Affine.finite_iff (Q := Q)).mpr hf
  have h := Affine.on_slice Q X
  obtain ⟨m,hm⟩ := Symbols.power_of_support h hb
  exact Mixed.onSlice_valid (slice_action ι X s u hc) hr h ⟨m,rank_power hm⟩

include hc in
theorem valid_within (hf : finiteOver ι X) (hb : symbolSupport ι X ⊆ shapeClosure Q xs) :
    ∀ Y, withinSet ι (rationalDomain s u) (points ι X) Y →
      validAt (ambient ι) u (Mixed.classes s xs) Y := by
  intro Y hy
  have h := (onSet_iff ι).mp hy.2
  exact valid_on_support ι Y s u hc h.1 hy.1 ((symbolSupport_mono ι Y h.1 hf h.2).trans hb)

end BMSZ.AC.Rees
