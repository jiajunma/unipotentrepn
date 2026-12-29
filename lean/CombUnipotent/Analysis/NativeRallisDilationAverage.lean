import CombUnipotent.Analysis.PositivePeterSeparation
import CombUnipotent.Analysis.NativeRallisDilationDefect

/-! # A nonzero finite compact section for a character of a closed subgroup -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell.Kernels QuotientDual
open BMSZ.Theory BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Tube
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] {S : Subgroup K} [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] {χ : S →* ℂ} (hc : Continuous χ)

def average (χ : S →* ℂ) (f : C(K,ℂ)) := ∫ s, f s.val * χ s⁻¹ ∂μ

include hc

omit [CompactSpace K] in
theorem average_cont : Continuous (average μ χ) := by
  let π : C(S,K) := ⟨Subtype.val,continuous_subtypeVal⟩
  exact (continuous_pair (dk := μ) (hc.comp continuous_inv)).comp
    (ContinuousMap.continuous_precomp π (Z := ℂ))

def averageL (hc : Continuous χ) : C(K,ℂ) →L[ℂ] ℂ :=
  { toFun := average μ χ
    map_add' := fun f g ↦ by
      have hi (f : C(K,ℂ)) : Integrable (fun s : S ↦ f s.val * χ s⁻¹) μ :=
        ((f.continuous.comp continuous_subtypeVal).mul (hc.comp
          continuous_inv)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp only [average,add_apply,add_mul,integral_add (hi f) (hi g)]
    map_smul' := fun c f ↦ by
      simp only [average,smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
      rfl
    cont := average_cont μ hc }

variable [T2Space K] [μ.IsOpenPosMeasure]

theorem finite_detect :
    ∃ f : C(K,ℂ), FiniteKernel f ∧ average μ χ f ≠ 0 := by
  let A := {s : S | (χ s⁻¹).re ≤ 0}
  let T := Subtype.val '' A
  have hat : IsClosed T := ((isClosed_le (hc.comp continuous_inv).re
    continuous_const).isCompact.image (continuous_subtypeVal (p := (· ∈ S)))).isClosed
  have hn : (1:K) ∉ T := by
    rintro ⟨s,hs,he⟩
    have h : s = 1 := Subtype.ext he
    norm_num [A,h] at hs
  obtain ⟨p,hp,hp',ht⟩ := exists_continuous_zero_one_of_isClosed hat
    (isClosed_singleton (x := 1)) (Set.disjoint_singleton_right.mpr hn)
  let g : C(K,ℂ) := ⟨fun k ↦ p k,p.continuous.ofReal⟩
  have he : average μ χ g ≠ 0 := by
    let q (s : S) := g s.val * χ s⁻¹
    have hq : Continuous q := (g.continuous.comp continuous_subtypeVal).mul
      (hc.comp continuous_inv)
    have h₀ (s : S) : 0 ≤ (q s).re := by
      change 0 ≤ ((p s.val : ℂ) * χ s⁻¹).re
      rw [Complex.re_ofReal_mul]
      rcases le_total 0 (χ s⁻¹).re with h|h
      · exact mul_nonneg (ht _).1 h
      have h' : p s.val = 0 := hp ⟨s,h,rfl⟩
      rw [h',zero_mul]
    have h₁ : (q 1).re ≠ 0 := by
      have h' : p 1 = 1 := hp' (Set.mem_singleton _)
      simp [q,g,h']
    have hi := hq.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    have h := integral_pos_of_integrable_nonneg_ne_zero hq.re hi.re h₀ h₁
    have heq : (∫ s, (q s).re ∂μ) = (average μ χ g).re := integral_re hi
    intro h'
    change 0 < ∫ s, (q s).re ∂μ at h
    rw [heq,h',Complex.zero_re] at h
    exact lt_irrefl _ h
  obtain ⟨f,hf,hk⟩ := mem_closure_iff_nhds.mp (dense_compact K g) _
    ((isOpen_ne_fun (average_cont μ hc) continuous_const).mem_nhds he)
  exact ⟨f,hk,hf⟩

end BMSZ.Analysis.StarExact.Dilation
