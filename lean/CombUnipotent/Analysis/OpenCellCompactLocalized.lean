import CombUnipotent.Analysis.OpenCellCompactProfile

/-! # A normalized local section and its scalar cutoffs -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
open scoped InnerProductSpace
variable {G H S : Type*} [Group G] [Group H] [Group S]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  [T2Space G] [T2Space H]
  {η : S →* H} {ι : G →* H} {θ : S → ℂ}
  {I X V : Type*} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {pr : H → X} {P : Bundle pr I V}
variable {E F W : Type*}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}
  {ev : H → F →L[ℂ] ℂ}

omit [IsUniformAddGroup F] [IsTopologicalGroup H] [T2Space H] in
theorem localized (Q : Cosets P η θ) (h : P.Contains ev) (i : I) (hi : pr 1 ∈ P.U i) :
    ∃ f, ev 1 f = 1 ∧ (∀ s, θ s * ev (η s⁻¹) f = 1) ∧
      ∀ b : V → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
        ∃ f', ∀ y, ev y f' = (scalarBump P i b (pr y) : ℂ) * ev y f := by
  let x := P.z i (pr 1)
  have hn : P.factor i 1 ≠ 0 := by
    obtain ⟨s,hs⟩ := (Q.quotient _ _).mp (P.target i _ hi).symm
    let y := P.lift i x
    have eq : η (s⁻¹)⁻¹ * y = 1 := (by rw [inv_inv]; exact hs.symm)
    have e := Q.normalized s⁻¹ y
    rw [eq] at e
    exact (mul_ne_zero_iff.mp (show θ s⁻¹ * P.C 1 y ≠ 0 by rw [e]; simp)).2
  let u (t : V) := Bundle.β x t * (P.factor i 1)⁻¹
  have hu : ContDiff ℝ ∞ u := (Bundle.β_smooth x).mul contDiff_const
  have hc : HasCompactSupport u := (Bundle.β_supported x).mul_right
  have he := P.smooth_extension i hc hu
  obtain ⟨f,hf⟩ := h _ he (P.supported _ _ hc)
  have e : ev 1 f = 1 := by
    rw [hf,Bundle.extend,ite_eq_left hi]
    have hβ : Bundle.β x x = 1 := by
      rw [Bundle.β,(Bundle.bump x).one_of_mem_closedBall
        (Metric.mem_closedBall_self (Bundle.bump x).rIn_pos.le),Complex.ofReal_one]
    change P.factor i 1 * (Bundle.β x x * (P.factor i 1)⁻¹) = 1
    rw [hβ,one_mul,mul_inv_cancel₀ hn]
  refine ⟨f,e,fun s ↦ ?_,fun b hb hk ↦ ?_⟩
  · have h' : pr (η s⁻¹) = pr 1 := (Q.quotient _ _).mpr ⟨s⁻¹,(mul_one _).symm⟩
    have eq : θ s * P.C (η s⁻¹) 1 = 1 := by simpa using Q.normalized s 1
    rw [hf,he.1 _ _ h',← mul_assoc,eq,one_mul,← hf,e]
  · have hk' : HasCompactSupport (fun t ↦ (b t : ℂ) * u t) :=
      (hk.comp_left Complex.ofReal_zero).mul_right
    have hb' : ContDiff ℝ ∞ (fun t ↦ (b t : ℂ) * u t) :=
      (Complex.ofRealCLM.contDiff.comp hb).mul hu
    obtain ⟨f',he'⟩ := h _ (P.smooth_extension i hk' hb') (P.supported _ _ hk')
    refine ⟨f',fun y ↦ ?_⟩
    by_cases hy : pr y ∈ P.U i
    · simp only [hf,he',Bundle.extend,scalarBump,ite_eq_left hy]; ring
    · simp [hf,he',Bundle.extend,scalarBump,hy]
end Compact
end BMSZ.Analysis.OpenCell
