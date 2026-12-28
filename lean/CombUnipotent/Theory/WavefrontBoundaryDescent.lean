import CombUnipotent.Theory.WavefrontBoundaryEstimate
import CombUnipotent.Theory.WavefrontBoundaryInterior

/-! # Reduction to larger tangent dimension at a real nilpotent boundary point -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

def orbitRank (C : ClassicalSpace V) (x : Chart V) : ℕ :=
  finrank ℝ (orbitTangent C (chart.symm x))

theorem orbitRank_chart (C : ClassicalSpace V) (X : Module.End ℂ V) :
    orbitRank C (chart X) = finrank ℝ (orbitTangent C X) := by
  rw [orbitRank,LinearEquiv.symm_apply_apply]

theorem stratum_closure_real {z : RealClasses C zs} {x : Chart V}
    (hx : x ∈ closure (stratum z)) : RealElement C (chart.symm x) := by
  have hr : closure (stratum z) ⊆ (realLie C : Set (Chart V)) :=
    closure_minimal (by rintro _ ⟨h,_,_⟩;exact h) (realLie C).isClosed_of_finiteDimensional
  exact hr hx

theorem kirillov_descent (z : RealClasses C zs)
    (h : ∀ X : Module.End ℂ V, RealElement C X → IsNilpotent X →
      chart X ∈ closure (stratum z) → chart X ∉ stratum z →
      (∀ y ∈ closure (stratum z), finrank ℝ (orbitTangent C X) < orbitRank C y →
        FiniteAt (kirillovMeasure z) y) → FiniteAt (kirillovMeasure z) (chart X)) :
    IsFiniteMeasureOnCompacts (kirillovMeasure z) := by
  apply finite_of_rank _ (orbitRank C) (d := finrank ℝ (Chart V))
    (fun x ↦ Submodule.finrank_le _)
  intro x ih
  by_cases hc : x ∈ closure (stratum z)
  · by_cases hx : x ∈ stratum z
    · exact kirillov_finite_at x hx
    obtain ⟨X,rfl⟩ := chart.surjective x
    have ht := stratum_closure_real hc
    have hn := stratum_closure_nilpotent hc
    rw [LinearEquiv.symm_apply_apply] at ht hn
    rw [orbitRank_chart] at ih
    exact h X ht hn hc hx (fun y _ ↦ ih y)
  exact finiteAt_outside (kirillov_concentrated z) hc

end BMSZ.Theory.WavefrontRow.Incidence.Germs
