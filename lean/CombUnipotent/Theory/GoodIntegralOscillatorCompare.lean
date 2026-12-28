import CombUnipotent.Theory.GoodIntegralOscillatorInput
import CombUnipotent.Analysis.IntegralTenMetricUnique

/-! # Comparison of a positive invariant form with a Hermitian invariant integral -/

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

/-- No positivity is required for the second form. -/
structure Hermitian (t : G →* (X →L[ℂ] X)) (C : Positive.Form X) : Prop where
  cont : Continuous fun z : X × X ↦ C z.1 z.2
  symm : ∀ x y, conj (C y x) = C x y
  invariant : ∀ g x y, C (t g x) (t g y) = C x y

variable (b : UnitaryForm (fun g ↦ t g) B) (c : Hermitian t C)

def Hermitian.read (x : X) : X →L[ℂ] ℂ :=
  ⟨C x,c.cont.comp (continuous_const.prodMk continuous_id)⟩

include c in
omit [CompactSpace K] [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] in
theorem Hermitian.adjoint {κ : K → ℂ} {v w : X → X}
    (hv : Metric.Average dk i t κ v)
    (hw : Metric.Average dk i t (fun k ↦ conj (κ k⁻¹)) w)
    (x y : X) : C (v x) y = C x (w y) := by
  have hv' : C y (v x) = _ := hv x (c.read y)
  have hw' : C x (w y) = _ := hw y (c.read x)
  rw [← c.symm (v x) y,hv',hw',← integral_conj,← integral_inv_eq_self
    (fun k ↦ conj (κ k⁻¹) * c.read x (t (i k)⁻¹ y)) dk]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k ↦ ?_
  change conj (κ k * C y (t (i k)⁻¹ x)) = conj (κ (k⁻¹)⁻¹) * C x (t (i k⁻¹)⁻¹ y)
  rw [map_mul,c.symm,inv_inv,map_inv i,inv_inv,← c.invariant (i k) _ y]
  change conj (κ k) * C ((t (i k) * t (i k)⁻¹) x) _ = _
  rw [← map_mul,mul_inv_cancel,map_one]
  rfl

include b c in
theorem block (hn : Nontrivial X) (ha : Admissible dk i t)
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (hsep : (Kernels.algebra (K := K)).SeparatesPoints) :
    ∃ E : Submodule ℂ X, FiniteDimensional ℂ E ∧ Nontrivial E ∧
      ∀ x ∈ E, ∃ y ∈ E, B y = C x := by
  obtain ⟨κ,hκ,hf,hz⟩ := Metric.nonzero (dk := dk) b hn hs hsep
  obtain ⟨P,_,h⟩ := ha κ hκ hf
  choose v hv hv' using h
  obtain ⟨x,hx⟩ := hz v hv'
  obtain ⟨Q,_,hQ⟩ := ha (fun k ↦ conj (κ k⁻¹))
    (continuous_star.comp (hκ.comp continuous_inv))
    (Kernels.conjugate (inverse_kernel hf))
  choose w hw hw' using hQ
  let E := Submodule.span ℂ (Set.range v)
  have hm (u) : v u ∈ E := Submodule.subset_span ⟨u,rfl⟩
  have hl : E ≤ P := Submodule.span_le.mpr (Set.range_subset_iff.mpr hv)
  refine ⟨E,Submodule.finiteDimensional_of_le hl,
    ⟨⟨v x,hm x⟩,0,fun e ↦ hx (congrArg Subtype.val e)⟩,?_⟩
  intro u hu
  induction hu using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨r,rfl⟩ := ha
    obtain ⟨z,hz⟩ := interpolate b Q (C r)
    refine ⟨v z,hm _,?_⟩
    ext1 y
    exact (Metric.adjoint b hv' hw' z y).trans
      ((hz _ (hw y)).trans (c.adjoint hv' hw' r y).symm)
  | zero => exact ⟨0,zero_mem _,by rw [map_zero,map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,he⟩ := hx
    obtain ⟨d,hd,hf⟩ := hy
    exact ⟨_,E.add_mem ha hd,by rw [map_add,map_add,he,hf]⟩
  | smul a x _ hx =>
    obtain ⟨y,hy,he⟩ := hx
    exact ⟨_,E.smul_mem a hy,by simp [he]⟩

end Comparison
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
