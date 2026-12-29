import CombUnipotent.AC.ReesOrbitLayers
import CombUnipotent.AC.ReesSliceDomain
import CombUnipotent.AC.BundleLayers

/-! # A common class read on the actual ideal layers and associated bundles
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q) {R : Type} [Ring R] [Algebra ℂ R]
    (ι : Affine.RingOf Q →ₐ[ℂ] R) (u : G →* Rˣ) (xs : DualPart)
    (X : ModuleCat.{0} R)

/-- The same element records the sums of the actual point fibres of all
ideal layers at each orbit, and the associated cycle of bundles. -/
def realizes (z : KGroup s xs) : Prop :=
  letI := Module.compHom X (algebraMap ℂ R)
  letI := Module.compHom X (ambient ι)
  letI : IsScalarTower ℂ (Poly V) X := complex_tower ι X
  ∃ (_ : IsNoetherian (Poly V) X) (d : Compatible s (move u X))
    (hr : Rational s (compactOp d)) (m : ℕ),
    power X (output Q xs) m = ⊥ ∧
    (∀ i : (orbitRanks Q xs).points,
      atOrbit s i z = ∑ n ∈ Finset.range m, layerClass d hr n i) ∧
    ∀ hc : ClassicalCover s, Bundles.extend hc xs z = Bundles.cycle hc xs (move u X)

theorem realizes_value (h : validAt (ambient ι) u (Mixed.classes s xs) X) :
    realizes s ι u xs X (cycleValue (ambient ι) u (Mixed.classes s xs) X) := by
  letI := Module.compHom X (algebraMap ℂ R)
  letI := Module.compHom X (ambient ι)
  letI : IsScalarTower ℂ (Poly V) X := complex_tower ι X
  change Mixed.Domain s xs (move u X) at h
  obtain ⟨hn,⟨m,hm⟩,d,hr⟩ := Mixed.domain_iff.mp h
  exact ⟨hn,d,hr,m,hm,fun i ↦ orbit_layers d hr i hm,fun _ ↦ rfl⟩

end BMSZ.AC.Rees
