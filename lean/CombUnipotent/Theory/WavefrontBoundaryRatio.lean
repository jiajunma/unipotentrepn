import CombUnipotent.Theory.WavefrontBoundaryTransfer

/-! # Uniform control by the dimension gap along the boundary -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {z : RealClasses C zs} (p : KKSChart z) {U B : Set (Chart V)}
    {f : Chart V → Chart V} {c : ℝ≥0∞}

theorem KKSChart.rank (y : ModelSpace p.dim) (hy : y ∈ p.domain) :
    orbitRank C (p.coord y) = p.dim :=
  (p.density y hy).2.1.trans (Fintype.card_fin _)

theorem KKSChart.bound_of_ratio {J : Chart V → ℝ} {m : ℕ} {t b : ℝ}
    (ht₀ : 0 < t) (ht : t < 1) (hJ : ContinuousOn J U)
    (hm : ∀ y ∈ U, t ^ (m+1) * J y ≤ b)
    (hr : ∀ y ∈ U, y ∈ stratum z → m < orbitRank C y)
    (hd : ∀ y ∈ p.window U, ParamDensity C (modelBasis p.dim) (f ∘ p.coord) y
      (t ^ p.dim * J (p.coord y) * p.weight y)) :
    p.JacobianBound f U (ENNReal.ofReal b) := by
  have hp : ContinuousOn p.coord (p.window U) :=
    fun y hy ↦ (p.density y hy.1).1.continuousAt.continuousWithinAt
  refine ⟨fun y ↦ t ^ p.dim * J (p.coord y) * p.weight y,(continuousOn_const.mul
    (hJ.comp hp (fun _ hy ↦ hy.2))).mul p.continuous_weight.continuousOn,?_⟩
  intro y hy
  refine ⟨hd y hy,?_⟩
  have h := hr _ hy.2 (p.image hy.1)
  rw [p.rank y hy.1] at h
  have h₁ := (hd y hy).nonneg
  have hp' := p.positive y hy.1
  have h₂ : 0 ≤ t ^ p.dim * J (p.coord y) :=
    nonneg_of_mul_nonneg_left h₁ hp'
  have hJ' : 0 ≤ J (p.coord y) := nonneg_of_mul_nonneg_right h₂ (pow_pos ht₀ _)
  rw [ENNReal.ofReal_mul h₂]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht₀.le ht.le h) hJ').trans
      (hm _ hy.2))) _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
