import CombUnipotent.Analysis.IntegralCompactDetect

/-! # Exact polynomial representation of all functionals on a finite coefficient space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

variable {ι K : Type*} (a : K → ι → ℂ) (j : ι → ι)
  (hj : ∀ i k, a k (j i) = conj (a k i))
variable [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  (ha : Continuous a)

omit [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] in
include ha in
theorem continuous_eval (p : MvPolynomial ι ℂ) : Continuous fun k ↦ eval (a k) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (continuous_const (y := c) : Continuous fun _ : K ↦ c)
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul ((continuous_apply i).comp ha)

variable (S : Submodule ℂ (K → ℂ)) (hc : ∀ f ∈ S, Continuous f)

def pairing (ha : Continuous a) (hc : ∀ f ∈ S, Continuous f) :
    MvPolynomial ι ℂ →ₗ[ℂ] Module.Dual ℂ S := by
  have hi (p : MvPolynomial ι ℂ) (f : S) : Integrable (fun k ↦ eval (a k) p * f.val k) dk :=
    ((continuous_eval a ha p).mul (hc _ f.prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact {
    toFun p := {
      toFun f := ∫ k, eval (a k) p * f.val k ∂dk
      map_add' f g := by
        simp only [Submodule.coe_add,Pi.add_apply,mul_add,integral_add (hi p f) (hi p g)]
      map_smul' c f := by
        simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
          mul_left_comm _ c,integral_const_mul] }
    map_add' p q := by
      ext f
      simp only [LinearMap.coe_mk,AddHom.coe_mk,map_add,add_mul,integral_add (hi p f) (hi q f),
        LinearMap.add_apply]
    map_smul' c p := by
      ext f
      simp only [LinearMap.coe_mk,AddHom.coe_mk,RingHom.id_apply,Algebra.smul_def,
        LinearMap.smul_apply,algebraMap_eq,eval_C,map_mul,mul_assoc,integral_const_mul]
      rfl }

include ha hc hj in
theorem kernel [FiniteDimensional ℂ S] (he : ∀ f ∈ S, Function.FactorsThrough f a)
    (L : Module.Dual ℂ S) :
    ∃ p : MvPolynomial ι ℂ, ∀ f : S, L f = ∫ k, eval (a k) p * f.val k ∂dk := by
  let T := pairing a dk S ha hc
  have h : L ∈ LinearMap.range T := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    obtain ⟨g,rfl⟩ := (Module.evalEquiv ℂ S).surjective φ
    have hz (p : MvPolynomial ι ℂ) : (∫ k, eval (a k) p * g.val k ∂dk) = 0 :=
      ((LinearMap.range T).mem_dualAnnihilator _).mp hφ (T p) ⟨p,rfl⟩
    have hg : g = 0 := Subtype.ext (detect a j hj dk ha (hc _ g.prop) (he _ g.prop) hz)
    change L g = 0
    rw [hg,map_zero]
  obtain ⟨p,rfl⟩ := h
  exact ⟨p,fun _ ↦ rfl⟩

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
