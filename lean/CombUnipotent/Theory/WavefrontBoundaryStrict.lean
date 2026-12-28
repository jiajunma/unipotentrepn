import CombUnipotent.Theory.WavefrontBoundaryJacobian

/-! # Strict measure contraction under a corrected square dilation -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℝ}

theorem kirillov_small_correct (z : RealClasses C zs) {x : Chart V}
    (hX : RealElement C (chart.symm x)) {U : Set (Chart V)} (hu : IsOpen U) (hx : x ∈ U)
    {f : Chart V → Chart V} (hf : ∀ y ∈ U, DifferentiableAt ℝ f y)
    (hi : Set.InjOn f U) (ho : ∀ y ∈ U, f y ∈ stratum z ↔ y ∈ stratum z)
    (hr : ∀ y ∈ U, y ∈ stratum z → orbitRank C x < orbitRank C y)
    (ht₀ : 0 < t) (ht : t < 1) (g : Chart V → C.realGroup)
    (L : Chart V → Chart V →L[ℝ] Chart V)
    (hL : ContinuousOn L U)
    (hT : ∀ y ∈ U, ∀ v, L y v - v ∈ orbitTangent C (chart.symm y))
    (he : ∀ y ∈ U, chart.symm (f y) = t ^ 2 • (g y).val.conj (chart.symm y))
    (hd : ∀ y ∈ U, ∀ v, fderiv ℝ f y v = t ^ 2 • adMatrix (g y) (L y v))
    (h₀ : f x = x) (hv : ∀ v ∈ orbitTangent C (chart.symm x), fderiv ℝ f x v = v) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ ∃ c : ℝ≥0∞, c < 1 ∧
      ∀ K ⊆ W, IsCompact K → kirillovMeasure z (f '' K) ≤ c * kirillovMeasure z K := by
  let J (y : Chart V) := |LinearMap.det (L y).toLinearMap|
  have hJ : ContinuousOn J U :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn hL).abs
  have hj : t ^ orbitRank C x * J x = 1 :=
    jacobian_at_center hX (g x) ht₀ (L := (L x).toLinearMap) (hT x hx)
      ((he x hx).symm.trans (congrArg chart.symm h₀))
      (fun v h ↦ (hd x hx v).symm.trans (hv v h))
  refine kirillov_small_near z ht₀ ht hu hx hi ho hJ hj hr ?_
  intro p y hy
  have h := (p.density y hy.1).correct (hf _ hy.2) (g _) ht₀
    (L := (L (p.coord y)).toLinearMap) (hT _ hy.2) (he _ hy.2) (hd _ hy.2)
  rw [Fintype.card_fin] at h
  exact h

end BMSZ.Theory.WavefrontRow.Incidence.Germs
