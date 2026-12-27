import CombUnipotent.Analysis.OpenCellCompactSections

/-! # The L² metric and the integration pairing on induced spaces -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction
open scoped InnerProductSpace

variable {G H Y Y' E F W U V D K Q : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {σ : G → U →L[ℂ] U}
  {M : Induction.Model H Y F W χ ρ} {N : Induction.Model H Y' V D χ σ}
  [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {P : Picture M K} {R : Picture N K}
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {ν : Measure K} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  {B : Pairing E U} {j : E →L[ℂ] Q} {v : U →L⋆[ℂ] Q}

variable {τ : ℂ →+* ℂ}

def image (ν : Measure K) [IsFiniteMeasure ν] (P : Picture M K) (j : E →SL[τ] Q) :
    fixed M.δ →SL[τ] Lp Q 2 ν := (ContinuousMap.toLp 2 ν ℂ).comp (sections P j)

theorem image_injective {j : E →SL[τ] Q} (hj : Function.Injective j) :
    Function.Injective (image ν P j) :=
  (ContinuousMap.toLp_injective ν).comp (sections_injective hj)

omit [ν.IsOpenPosMeasure] in
theorem image_pair {v : U →SL[τ] Q} (x : fixed N.δ) (y : fixed M.δ) :
    ⟪image ν R v x, image ν P j y⟫_ℂ =
      ∫ k, ⟪v (R.ev k x), j (P.ev k y)⟫_ℂ ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) ν (𝕜 := ℂ) (sections R v x),
    ContinuousMap.coeFn_toLp (p := 2) ν (𝕜 := ℂ) (sections P j y)] with k hk hk'
  exact congrArg₂ (Inner.inner ℂ) hk hk'

omit [ν.IsOpenPosMeasure] in
theorem image_value (c : CompactPair P.ev R.ev B)
    (hb : ∀ x y, B x y = ⟪v y,j x⟫_ℂ) (d : fixed N.δ) (a : fixed M.δ) :
    (c.form ν).flip d a = ⟪image ν R v d, image ν P j a⟫_ℂ := by
  rw [image_pair]
  change c.form ν a d = _
  rw [CompactPair.formula]
  simp only [hb]

variable [Group K] [IsTopologicalGroup K] [ν.IsMulRightInvariant]
  {i : K →* H}

/- The section formula for right translation. -/
omit [CompactSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] in
theorem ev_mul (h : ∀ k x, M.b (i k) (P.base x) = P.base (x*k)) (k x a) :
    P.ev x (M.target (i k) a) = P.ev (x*k) a := by
  change M.fib.ev (P.base x) (M.R (i k) a.val) = _
  rw [M.rightW,h]
  rfl

omit [ν.IsOpenPosMeasure] in
theorem image_compact (h : ∀ k x, M.b (i k) (P.base x) = P.base (x*k)) (k x y) :
    ⟪image ν P j (M.target (i k) x),image ν P j y⟫_ℂ =
      ⟪image ν P j x,image ν P j (M.target (i k)⁻¹ y)⟫_ℂ := by
  rw [image_pair,image_pair,← map_inv i]
  simp_rw [ev_mul h]
  rw [← integral_mul_right_eq_self
    (fun a ↦ ⟪j (P.ev a x),j (P.ev (a*k⁻¹) y)⟫_ℂ) k]
  simp

end Compact
end BMSZ.Analysis.OpenCell
