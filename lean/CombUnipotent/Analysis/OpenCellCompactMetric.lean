import CombUnipotent.Analysis.OpenCellCompactCommon

/-! # The common Hilbert realization of the two compact inductions -/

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
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] {z : K → Z}
variable [Group K] [IsTopologicalGroup K] [ν.IsMulRightInvariant]
  {i : K →* H}

open Closure

theorem metric (c : CompactPair P.ev R.ev B) (hz : Continuous z)
    (hj : DenseRange j) (hv : DenseRange v)
    (hP : ∀ k, DenseRange (P.ev k)) (hR : ∀ k, DenseRange (R.ev k))
    (a : FlagSection P z) (b : FlagSection R z)
    (he : ∀ d c x y, z x = z y →
      dist (v (R.ev x d)) (j (P.ev x c)) = dist (v (R.ev y d)) (j (P.ev y c)))
    (h : ∀ k x, M.b (i k) (P.base x) = P.base (x*k))
    (hb : ∀ x y, B x y = ⟪v y,j x⟫_ℂ)
    (hi : Function.Injective j) (hi' : Function.Injective v) :
    ∃ (J : fixed M.δ →L[ℂ] hilbert ν P j) (V' : fixed N.δ →L⋆[ℂ] hilbert ν P j),
      MetricPair i M.target (c.form ν).flip J V' ∧
      Function.Injective J ∧ Function.Injective V' ∧ DenseRange V' ∧
      normA J = normA (image ν P j) ∧ normD V' = normD (image ν R v) := by
  have hd := common (ν := ν) hz hj hv hP hR a b he
  refine ⟨primal ν P j,contra hd,
    ⟨primal_dense,image_value c hb,image_compact h⟩,
    fun _ _ e ↦ image_injective (ν := ν) (P := P) hi (congrArg Subtype.val e),
    fun _ _ e ↦ image_injective (ν := ν) (P := R) hi' (congrArg Subtype.val e),
    contra_dense hd,?_,?_⟩
  · ext; rfl
  · ext; rfl

end Compact
end BMSZ.Analysis.OpenCell
