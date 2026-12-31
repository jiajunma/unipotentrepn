import CombUnipotent.LeviExtension.PencilOrbitSum
import CombUnipotent.LeviExtension.WittPunctured

/-! # Choose the representative ratio a * b⁻¹ and cancel conjugations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {X J Y : End ℂ V} {G : Type} [Group G] (s : Cover G Q)

/-- Choose the representative ratio a * b⁻¹ and cancel conjugations. -/
theorem pencil_orbit_extension {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {G : Type} [Group G] (s : Cover G Q)
    (i l : V ≃ₗ[ℂ] V) (hi : i ∈ Q.complexK) (hl : l ∈ Q.complexK)
    (A : End ℂ V) :
    ∃ g : G, (s.rep g).conj (l.conj A) = i.conj A := by
  obtain ⟨a, ha⟩ := s.onto i hi
  obtain ⟨b, hb⟩ := s.onto l hl
  refine ⟨a * b⁻¹, ?_⟩
  rw [map_mul, map_inv, ha, hb]
  exact pencil_orbit_sum i l A

end BMSZ.Theory.LeviExtension.Effective
