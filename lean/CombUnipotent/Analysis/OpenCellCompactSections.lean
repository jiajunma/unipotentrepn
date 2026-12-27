import CombUnipotent.Analysis.OpenCellCompactPatching

/-! # Compact section vectors attached to a fibre embedding -/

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

variable {τ : ℂ →+* ℂ} {j : E →SL[τ] Q}

def sections (P : Picture M K) (j : E →SL[τ] Q) :
    fixed M.δ →SL[τ] C(K,Q) where
  toFun a := ⟨fun k ↦ j (P.ev k a),
    j.continuous.comp (P.continuous_ev.comp (continuous_const.prodMk continuous_id))⟩
  map_add' := by intro x y; ext; simp
  map_smul' := by intro c x; ext; simp [map_smulₛₗ]
  cont := ContinuousMap.continuous_of_continuous_uncurry _
    (j.continuous.comp P.continuous_ev)

omit [CompactSpace K] in
theorem sections_apply (a : fixed M.δ) (k) :
    sections P j a k = j (P.ev k a) := rfl

omit [CompactSpace K] in
theorem sections_injective (hj : Function.Injective j) :
    Function.Injective (sections P j) := by
  intro x y h
  apply sub_eq_zero.mp
  apply P.detect
  intro k
  change P.ev k (x-y) = 0
  rw [map_sub,sub_eq_zero]
  exact hj (congrArg (fun f : C(K,Q) ↦ f k) h)

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {z : K → Z}

/-- Tests on the compact flag, phrased before the fibre embedding. -/
def FlagSection (P : Picture M K) (z : K → Z) : Prop :=
  ∀ a, ∀ b : Z → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
    ∃ a', ∀ k, P.ev k a' = (b (z k) : ℂ) • P.ev k a

theorem FlagSection.closure (h : FlagSection P z) (hz : Continuous z)
    (hj : DenseRange j) (he : ∀ k, DenseRange (P.ev k))
    (hs : ∀ c : ℝ, τ c = c) (f : C(K,Q))
    (hf : ∀ d x y, z x = z y →
      dist (f x) (sections P j d x) = dist (f y) (sections P j d y)) :
    f ∈ closure (Set.range (sections P j)) := by
  apply uniform_patch _ f hz (fun k ↦ hj.comp (he k) j.continuous) hf
  intro d e b hb hc
  obtain ⟨w,hw⟩ := h (e-d) b hb hc
  refine ⟨d+w,fun x ↦ ?_⟩
  simp only [sections_apply]
  simp only [map_add,hw,map_smulₛₗ,hs,map_sub]

end Compact
end BMSZ.Analysis.OpenCell
