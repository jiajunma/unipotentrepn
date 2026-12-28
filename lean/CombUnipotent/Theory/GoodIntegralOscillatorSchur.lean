import CombUnipotent.Theory.GoodIntegralOscillatorCompare

/-! # An invariant Hermitian form acquires its sign from a single vector -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

namespace Comparison
open Analysis.SectionTen.Moment

variable {G X : Type*} [Group G] [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {t : G →* (X →L[ℂ] X)} {B C : Positive.Form X}
  {K : Type*} [Group K] {i : K →* G} [TopologicalSpace K] [MeasurableSpace K]
  [IsTopologicalGroup K] [BorelSpace K] [CompactSpace K] {dk : Measure K}
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsInvInvariant]

variable (b : UnitaryForm (fun g ↦ t g) B) (c : Hermitian t C)

include b in
theorem eigen (E : Submodule ℂ X) [FiniteDimensional ℂ E] [Nontrivial E]
    (h : ∀ x ∈ E, ∃ y ∈ E, B y = C x) :
    ∃ (r : ℂ) (x : X), x ≠ 0 ∧ C x = r • B x := by
  have hr (x : E) : ∃ y : E, B y = C x := by
    obtain ⟨y,hy,he⟩ := h x x.prop
    exact ⟨⟨y,hy⟩,he⟩
  choose f hf using hr
  let T : Module.End ℂ E :=
    { toFun := f
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Metric.injective b
        simp [hf]
      map_smul' := by
        intro a x
        apply Subtype.ext
        apply Metric.injective b
        simp [hf] }
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue T
  obtain ⟨x,hx,hn⟩ := hz.exists_hasEigenvector
  refine ⟨conj z,x,fun h ↦ hn (Subtype.ext h),?_⟩
  rw [← hf]
  change B (T x) = _
  rw [Module.End.mem_eigenspace_iff.mp hx]
  simp

include b c

theorem proportional (hn : Nontrivial X) (ha : Admissible dk i t)
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (hsep : (Kernels.algebra (K := K)).SeparatesPoints)
    (hi : Positive.Irreducible (fun g ↦ (t g).toLinearMap)) :
    ∃ z : ℂ, ∀ x y, C x y = z * B x y := by
  obtain ⟨E,hE,hn',h⟩ := block b c hn ha hs hsep
  obtain ⟨z,x,hx,he⟩ := eigen b E h
  let N := Metric.proportionalSpace B C z
  have hc : IsClosed (N : Set X) := by
    have e : (N : Set X) = ⋂ y : X, {x | C x y = z * B x y} := by
      ext x
      rw [Set.mem_iInter]
      exact LinearMap.ext_iff
    rw [e]
    exact isClosed_iInter fun y ↦ isClosed_eq
      (c.cont.comp (continuous_id.prodMk continuous_const))
      (continuous_const.mul (b.continuous.comp (continuous_id.prodMk continuous_const)))
  have ht (g : G) (u) (hu : u ∈ N) : t g u ∈ N := by
    change C u = _ at hu
    refine LinearMap.ext fun y ↦ ?_
    have e : t g (t g⁻¹ y) = y := by
      change (t g * t g⁻¹) y = _
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    change C (t g u) y = z * B (t g u) y
    rw [← e,c.invariant,b.invariant,hu]
    rfl
  have hn : N = ⊤ := (hi _ hc ht).resolve_left (by
    intro e
    exact hx ((Submodule.mem_bot ℂ).mp (e ▸ (show x ∈ N from he))))
  refine ⟨z,fun u v ↦ ?_⟩
  have hu : C u = z • B u := show u ∈ N from hn.symm ▸ Submodule.mem_top
  exact DFunLike.congr_fun hu v

omit c in
theorem scale {u : X} (hu : u ≠ 0) {a : ℝ} (ha : 0 < a) (he : C u u = (a : ℂ))
    {z : ℂ} (hz : ∀ x y, C x y = z * B x y) :
    0 < a / (B u u).re ∧ ∀ x y, C x y = ((a / (B u u).re : ℝ) : ℂ) * B x y := by
  have hb := b.positive u hu
  have hr : ((B u u).re : ℂ) = B u u := Complex.conj_eq_iff_re.mp (b.hermitian u u)
  have h₀ : B u u ≠ 0 := by rw [← hr]; exact Complex.ofReal_ne_zero.mpr hb.ne'
  refine ⟨div_pos ha hb,fun x y ↦ ?_⟩
  rw [hz,Complex.ofReal_div,hr,← he,hz u u,mul_div_cancel_right₀ _ h₀]

end Comparison
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
