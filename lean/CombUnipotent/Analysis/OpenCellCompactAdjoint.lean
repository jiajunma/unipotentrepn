import CombUnipotent.Analysis.OpenCellCompactAxes

/-! # Differentiation in varying conjugate directions -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
open Closure
variable {K E : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E] [FirstCountableTopology E]
  {σ : K →* (E →L[ℂ] E)}
  {P : Set (ℝ → K)}
variable {p : K → ℝ → K} {U L : Type*} [Group L]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U] [T2Space U]
  {ev : E →L[ℂ] U} {S : L → U →L[ℂ] U} {Y : Set (ℝ → L)} {j : L →* K}

theorem Built.expansion (h : ∀ x, Continuous fun k ↦ σ k x) (hw : WeakOn σ P)
    (hp : Built P p) :
    ∃ (n : ℕ) (T : Fin n → E →L[ℂ] E) (C : ℝ), 0 ≤ C ∧ (∀ i, Word σ P (T i)) ∧
      ∀ k, ∃ b : Fin n → ℂ, (∑ i, ‖b i‖) ≤ C ∧
        ∀ x, Tendsto (delta (fun t ↦ σ (p k t) x)) atTop (𝓝 (∑ i, b i • T i x)) := by
  induction hp with
  | one =>
    refine ⟨0,Fin.elim0,0,le_rfl,(fun i ↦ i.elim0),fun _ ↦ ⟨Fin.elim0,by simp,fun x ↦ ?_⟩⟩
    unfold delta
    simp
  | @axis d hd hs a ha hz hc =>
    obtain ⟨T,hT⟩ := (hw d hd).derivative
    obtain ⟨C,hC⟩ := (isCompact_range hc.norm).bddAbove
    have e (k) : ‖deriv (a k) 0‖ ≤ C := hC (Set.mem_range_self k)
    refine ⟨1,fun _ ↦ T,C,(norm_nonneg _).trans (e 1),fun _ ↦ .derivative hd hT,
      fun k ↦ ⟨fun _ ↦ ↑(deriv (a k) 0),by simpa using e k,fun x ↦ ?_⟩⟩
    simpa only [Fin.sum_univ_one] using axis_chain hs (hw d hd) hT (ha k) (hz k) x
  | mul hf hg ih₁ ih₂ =>
    obtain ⟨n,T,C,hC,hT,he⟩ := ih₁
    obtain ⟨m,R,D,hD,hR,he'⟩ := ih₂
    refine ⟨n+m,Fin.append T R,C+D,add_nonneg hC hD,?_,fun k ↦ ?_⟩
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j; simpa only [Fin.append_left] using hT j
      · intro j; simpa only [Fin.append_right] using hR j
    · obtain ⟨a,ha,h₁⟩ := he k
      obtain ⟨b,hb,h₂⟩ := he' k
      refine ⟨Fin.append a b,?_,fun x ↦ ?_⟩
      · simpa only [Fin.sum_univ_add,Fin.append_left,Fin.append_right] using add_le_add ha hb
      · simpa only [Fin.sum_univ_add,Fin.append_left,Fin.append_right] using
          mul_limit h hf hg (h₁ x) (h₂ x)

/-- A local group coordinate hypothesis for conjugating the chosen small
compact axes into products of large compact axes. -/
def Conjugation (j : L →* K) (Y : Set (ℝ → L)) (P : Set (ℝ → K)) : Prop :=
  ∀ d ∈ Y, ∃ p, Built P p ∧ ∀ k, p k =ᶠ[𝓝 (0 : ℝ)] fun t ↦ k⁻¹ * j (d t) * k

omit [IsUniformAddGroup U] in
theorem Conjugation.transfer (g : Conjugation j Y P)
    (h : ∀ x, Continuous fun k ↦ σ k x) (hw : WeakOn σ P)
    (he : ∀ d ∈ Y, ∀ t x, ev (σ (j (d t)) x) = S (d t) (ev x))
    (R) (hR : Word S Y R) : Transfer ev σ P R := by
  apply transfer_words _ hR
  intro d hd A hA
  obtain ⟨p,hp,hp'⟩ := g d hd
  obtain ⟨n,T,C,hC,hT,H⟩ := hp.expansion h hw
  refine ⟨n,T,C,hC,hT,fun k ↦ ?_⟩
  obtain ⟨b,hb,hb'⟩ := H k
  refine ⟨b,hb,fun x ↦ ?_⟩
  have he' (t) (ht : p k t = k⁻¹ * j (d t) * k) :
      ev (σ k (σ (p k t) x)) = S (d t) (ev (σ k x)) := by
    have mul (l m : K) : σ (l * m) x = σ l (σ m x) := by rw [map_mul]; rfl
    rw [← he d hd,← mul,← mul,ht,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  have ht := ((ev.continuous.comp (σ k).continuous).tendsto _).comp (hb' x)
  simp only [Function.comp_apply,map_sum,map_smul] at ht
  apply tendsto_nhds_unique (hA (ev (σ k x)))
  refine ht.congr' ?_
  filter_upwards [step_lim.eventually (hp' k)] with m hm
  simp only [Function.comp_apply,delta,map_smul,map_sub,
    he' (step m) hm,he' 0 (hp' k).eq_of_nhds]
end Compact
end BMSZ.Analysis.OpenCell
