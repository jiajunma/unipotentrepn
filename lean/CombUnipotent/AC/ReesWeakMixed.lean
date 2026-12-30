import CombUnipotent.AC.ReesWeakLayers

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
    {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M}

/-- Forgetting the valid mixed class reads the actual module at every open orbit. -/
theorem mixed_reads (hv : (Mixed.classes s xs).valid v) :
    (orbitRanks Q xs).reads M
      (Stabilizer.weak s (orbitRanks Q xs) ((Mixed.classes s xs).value v)) := by
  have hdom : Mixed.Domain s xs v := hv
  obtain ⟨hnoeth, ⟨m, hm⟩, d, hr⟩ := Mixed.domain_iff.mp hdom
  haveI : IsNoetherian (Poly V) M := hnoeth
  refine weak_of_layers d hr hm ((Mixed.classes s xs).value v) ?_
  intro i
  exact orbit_layers d hr i hm

end BMSZ.AC.Rees
