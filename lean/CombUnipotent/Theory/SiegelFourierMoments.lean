import CombUnipotent.Theory.SiegelFourierFibres

/-! # The common nullspace of the determinant Fourier coefficients -/

noncomputable section

namespace BMSZ.Theory.SiegelFourier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

open MeasureTheory Topology Filter
variable {K : Type} [Group K] [TopologicalSpace K] (χ : K →* ℂ) (hχ : Continuous χ)
variable [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  (μ : Measure K) [IsFiniteMeasure μ]

def mode (m : ℤ) : C(K,ℂ) := ⟨_,cont χ hχ m⟩

def moments : Submodule ℂ C(K,ℂ) :=
  ⨅ m : ℤ, (Cutoff.form μ (mode χ hχ m)).ker

theorem mem_moments (f : C(K,ℂ)) :
    f ∈ moments χ hχ μ ↔ ∀ m : ℤ, (∫ k, χ k ^ m * f k ∂μ) = 0 := by
  rw [moments,Submodule.mem_iInf]
  rfl

theorem shift (f : C(K,ℂ)) (hf : f ∈ moments χ hχ μ) (n : ℤ) :
    mode χ hχ n * f ∈ moments χ hχ μ := by
  apply (mem_moments ..).mpr
  intro m
  refine Eq.trans ?_ ((mem_moments ..).mp hf (m+n))
  apply integral_congr_ae
  refine Eventually.of_forall fun k ↦ ?_
  change χ k ^ m * (χ k ^ n * f k) = χ k ^ (m+n) * f k
  rw [← mul_assoc,zpow_add₀ (nonzero χ k)]

omit [Group K] in
theorem bounded (f : C(K,ℂ)) : Continuous (Cutoff.form μ f) := by
  let r := Cutoff.spherical μ (fun _ ↦ 1) * ‖f‖
  refine ((Cutoff.form μ f).mkContinuous r ?_).continuous
  intro g
  have h := Cutoff.compact_sup_bound id (integrable_const (μ := μ) (1 : ℂ)) f g
  simpa only [Cutoff.form_apply,Cutoff.pairing,Cutoff.translate,id_eq,one_mul,r] using h

theorem closed : IsClosed (moments χ hχ μ : Set C(K,ℂ)) := by
  rw [moments,Submodule.coe_iInf]
  exact isClosed_iInter fun m ↦ isClosed_eq (bounded μ (mode χ hχ m)) continuous_const

end BMSZ.Theory.SiegelFourier
