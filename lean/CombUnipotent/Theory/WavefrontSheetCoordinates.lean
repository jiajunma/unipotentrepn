import CombUnipotent.Theory.WavefrontFibreValues

/-! # Euclidean test functions isolating one real matrix class -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart}

/-- Endomorphisms in a finite-dimensional auxiliary Euclidean space.
The real Lie algebra is the locus cut out by the two real-form equations. -/
abbrev Chart (V : Type) [AddCommGroup V] [Module ℂ V] :=
  EuclideanSpace ℂ (Fin (finrank ℂ (Module.End ℂ V)))

def chart : Module.End ℂ V ≃ₗ[ℂ] Chart V :=
  (Module.finBasis ℂ _).equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm

theorem continuous_chart_symm :
    Continuous[_, Euclidean.topology (Module.End ℂ V)] (chart (V := V)).symm := by
  apply Euclidean.of_coordinates
  intro l
  exact (l.comp chart.symm.toLinearMap).continuous_of_finiteDimensional

def Probe (f : Chart V → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f

/-- Matrix realisation of a single real orbit. -/
def stratum (z : RealClasses C zs) : Set (Chart V) :=
  {x | ∃ (h : RealElement C (chart.symm x)) (h' : HasColumns (chart.symm x) zs),
    RealClasses.ofMatrix h h' = z}

theorem chart_mem (ht : RealElement C T) (hc : HasColumns T zs) :
    chart T ∈ stratum (RealClasses.ofMatrix ht hc) := by
  change ∃ (_ : RealElement C (chart.symm (chart T))) (_ : HasColumns _ zs), _
  simp only [LinearEquiv.symm_apply_apply]
  exact ⟨ht,hc,trivial⟩

end BMSZ.Theory.WavefrontRow.Incidence
