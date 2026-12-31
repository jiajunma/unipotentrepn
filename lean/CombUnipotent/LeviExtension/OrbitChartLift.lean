import CombUnipotent.LeviExtension.OrbitChartMap
import CombUnipotent.LeviExtension.OrbitChartEntryMap
import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection

/-! # Split the bracket surjection to obtain the required lift -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (T : End ℂ V)

/-- Split the bracket surjection to obtain the required lift. -/
theorem orbit_chart_lift (ht : T ∈ C.p) : ∃ r : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] End ℂ V, ∀ x, r x ∈ C.k ∧ ⁅r x, T⁆ = x.val := by
  obtain ⟨q, hq⟩ := orbit_chart_map (C := C) (T := T) ht
  have hq_surj : Function.Surjective q :=
    orbit_chart_entry_map (C := C) (T := T) ht q hq
  obtain ⟨s, hs⟩ :=
    q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq_surj)
  have hqs : ∀ x, q (s x) = x := by
    intro x
    simpa using DFunLike.congr_fun hs x
  refine ⟨C.k.subtype.comp s, fun x => ?_⟩
  constructor
  · change (s x).val ∈ C.k
    exact (s x).property
  · change ⁅(s x).val, T⁆ = x.val
    calc
      ⁅(s x).val, T⁆ = (q (s x)).val := (hq (s x)).symm
      _ = x.val :=
        congrArg (fun y : ↥(orbit_directions C T ⊓ C.p) => y.val) (hqs x)

end BMSZ.Theory.LeviExtension.Effective
