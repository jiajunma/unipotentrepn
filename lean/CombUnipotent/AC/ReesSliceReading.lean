import CombUnipotent.AC.ReesSliceDomain
import CombUnipotent.AC.ReesCycleAdditive

/-! # Equal integral fibre classes on every common orbit bound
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
variable (Y : ModuleCat.{0} R)

include hc in
theorem same_cycle (hx : finiteOver ι X) (hy : finiteOver ι Y)
    (hr : rationalDomain s u X) (ht : rationalDomain s u Y)
    (hp : points ι X = points ι Y)
    (he : sameClass.{0} (withinSet ι (rationalDomain s u) (points ι X)) X Y)
    (hb : symbolSupport ι X ⊆ shapeClosure Q xs) :
    cycleValue (ambient ι) u (Mixed.classes s xs) X =
      cycleValue (ambient ι) u (Mixed.classes s xs) Y := by
  apply read_cycle (ambient ι) u (Mixed.classes s xs) (valid_within ι X s u hc hx hb)
  · exact ⟨hr,(onSet_iff ι).mpr ⟨hx,Set.Subset.rfl⟩⟩
  · exact ⟨ht,(onSet_iff ι).mpr ⟨hy,hp.ge⟩⟩
  exact he

end BMSZ.AC.Rees
