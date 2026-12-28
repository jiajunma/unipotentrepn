import CombUnipotent.Theory.WavefrontSheetMeasures

/-! # Separating all leading coefficients by smooth compactly supported tests -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart}

variable (D : Orbital C zs) (m : OrbitCycle C zs)

def leading (f : Chart V → ℝ) : ℝ :=
  ∑ z ∈ m.support, (m z : ℝ) * ∫ x, f x ∂D.μ z

/-- Test supports confined to this window cannot see another real orbit
of the same shape or any lower stratum. -/
def window (z : RealClasses C zs) : Set (Chart V) :=
  {x | RealElement C (chart.symm x) → Below (chart.symm x) zs → x ∈ stratum z}

theorem leading_local (z : RealClasses C zs) {f : Chart V → ℝ}
    (hf : Function.support f ⊆ window z) :
    leading D m f = (m z : ℝ) * ∫ x, f x ∂D.μ z := by
  unfold leading
  refine Finset.sum_eq_single z ?_ ?_
  · intro w _ hw
    have he : ∀ᵐ x ∂D.μ w, f x = 0 := by
      filter_upwards [D.concentrated w] with x hx
      by_contra h
      obtain ⟨h',hc,_⟩ := (show x ∈ stratum w from hx)
      exact hw (stratum_unique hx (hf h h' (fun i ↦ (hc i).le)))
    rw [integral_eq_zero_of_ae he,mul_zero]
  intro h
  simp [Finsupp.notMem_support_iff.mp h]

end BMSZ.Theory.WavefrontRow.Incidence
