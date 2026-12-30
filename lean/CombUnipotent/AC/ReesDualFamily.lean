import CombUnipotent.AC.ReesSliceReading
import CombUnipotent.AC.TargetSymbols

/-! # Equality on the supported category with inverse vacuum coordinates
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit BMSZ.Orbit.Levi
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q) {R : Type} [Ring R] [Algebra ℂ R]
    (ι : Affine.RingOf Q →ₐ[ℂ] R) (u : G →* Rˣ) (xs : DualPart)
    (W : ModuleCat.{0} R)
    (Y : ModuleCat.{0} R)
    (hc : ∀ g a, ι (Affine.action s g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))

include hc in
theorem dual_family (hs : ClassicalCover s) (hx : finiteOver ι W) (hy : finiteOver ι Y)
    (hr : rationalDomain s u W) (ht : rationalDomain s u Y)
    (hp : points ι W = points ι Y)
    (he : sameClass.{0} (withinSet ι (rationalDomain s u) (points ι W)) W Y)
    (hb : symbolSupport ι W ⊆ shapeClosure Q xs) :
    cycleValue (ambient ι) u (Mixed.classes (dualCover s) xs) W =
      cycleValue (ambient ι) u (Mixed.classes (dualCover s) xs) Y := by
  have hv (Z : ModuleCat.{0} R) (hZ : withinSet ι (rationalDomain s u) (points ι W) Z) :
      validAt (ambient ι) u (Mixed.classes (dualCover s) xs) Z := by
    let := Module.compHom Z (ambient ι)
    exact Commutative.valid_dual hs (v := move u Z) (valid_within ι W s u hc hx hb Z hZ)
  apply read_cycle (ambient ι) u (Mixed.classes (dualCover s) xs) hv
  · exact ⟨hr,(onSet_iff ι).mpr ⟨hx,Set.Subset.rfl⟩⟩
  · exact ⟨ht,(onSet_iff ι).mpr ⟨hy,hp.ge⟩⟩
  exact he

end BMSZ.AC.Rees
