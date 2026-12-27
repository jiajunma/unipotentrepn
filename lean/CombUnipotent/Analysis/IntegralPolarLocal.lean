import CombUnipotent.Analysis.IntegralPolarNumerator

/-! # Localizing polynomial expressions and gluing them on a closed affine set -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
open Module MvPolynomial
open scoped Classical TensorProduct

variable {ι M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

def Local (Z : Set (ι → ℂ)) (x : ι → ℂ) (f : (ι → ℂ) → M) : Prop :=
  ∃ d : MvPolynomial ι ℂ, eval x d ≠ 0 ∧
    ∃ F, Expression F ∧ ∀ z ∈ Z, F z = eval z d • f z

variable {Z : Set (ι → ℂ)} {x : ι → ℂ} {f g : (ι → ℂ) → M}

theorem Expression.local (hf : Expression f) : Local Z x f :=
  ⟨1,by simp,f,hf,fun z _ ↦ by rw [map_one,one_smul]⟩

theorem Local.add (hf : Local Z x f) (hg : Local Z x g) :
    Local Z x (fun z ↦ f z + g z) := by
  obtain ⟨d,hd,F,hF,he⟩ := hf
  obtain ⟨e,he',G,hG,hh⟩ := hg
  refine ⟨d*e,by rw [map_mul]; exact mul_ne_zero hd he',_,
    (Expression.smul ⟨e,fun _ ↦ rfl⟩ hF).add (Expression.smul ⟨d,fun _ ↦ rfl⟩ hG),?_⟩
  intro z hz
  rw [he z hz,hh z hz,map_mul,smul_add,smul_comm,mul_smul,mul_smul]

theorem Local.post (hf : Local Z x f) (a : M →ₗ[ℂ] N) :
    Local Z x (fun z ↦ a (f z)) := by
  obtain ⟨d,hd,F,hF,he⟩ := hf
  exact ⟨d,hd,_,hF.post a,fun z hz ↦ by rw [he z hz,map_smul]⟩

theorem Local.pair {g : (ι → ℂ) → N} (a : M →ₗ[ℂ] N →ₗ[ℂ] P)
    (hf : Local Z x f) (hg : Local Z x g) : Local Z x (fun z ↦ a (f z) (g z)) := by
  obtain ⟨d,hd,F,hF,he⟩ := hf
  obtain ⟨e,he',G,hG,hh⟩ := hg
  refine ⟨d*e,by rw [map_mul]; exact mul_ne_zero hd he',_,Expression.pair a hF hG,?_⟩
  intro z hz
  rw [he z hz,hh z hz,map_mul,map_smul a,LinearMap.smul_apply,map_smul,mul_smul]

theorem Local.smul {p : (ι → ℂ) → ℂ} (hp : Local Z x p) (hf : Local Z x f) :
    Local Z x (fun z ↦ p z • f z) := Local.pair (LinearMap.lsmul ℂ M) hp hf

theorem Scalar.expression {p : (ι → ℂ) → ℂ} (hp : Scalar p) : Expression p := by
  obtain ⟨q,hq⟩ := hp
  simpa only [smul_eq_mul,mul_one,hq] using Expression.pure q (1:ℂ)

theorem Local.polynomial {κ : Type*} (w : (ι → ℂ) → (κ → ℂ))
    (hw : ∀ i, Local Z x (fun z ↦ w z i)) (p : MvPolynomial κ ℂ) :
    Local Z x (fun z ↦ eval (w z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact (Expression.constant _).local
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.smul (hw i)

theorem Local.compose {κ : Type*} (w : (ι → ℂ) → (κ → ℂ))
    (hw : ∀ i, Local Z x (fun z ↦ w z i)) {F : (κ → ℂ) → M} (hf : Expression F) :
    Local Z x (fun z ↦ F (w z)) := by
  induction hf with
  | pure p m => exact (polynomial w hw p).smul (Expression.constant m).local
  | add _ _ ih ig => exact ih.add ig

def denominators (Z : Set (ι → ℂ)) (f : (ι → ℂ) → M) : Ideal (MvPolynomial ι ℂ) where
  carrier := {d | ∃ F, Expression F ∧ ∀ z ∈ Z, F z = eval z d • f z}
  zero_mem' := ⟨_,Expression.constant 0,by simp⟩
  add_mem' := by
    rintro d e ⟨F,hF,h⟩ ⟨G,hG,h'⟩
    exact ⟨_,hF.add hG,fun z hz ↦ by rw [h z hz,h' z hz,map_add,add_smul]⟩
  smul_mem' := by
    rintro d e ⟨F,hF,h⟩
    exact ⟨_,Expression.smul ⟨d,fun _ ↦ rfl⟩ hF,fun z hz ↦ by
      rw [h z hz,smul_eq_mul,map_mul,mul_smul]⟩

theorem Local.glue [Fintype ι] {J : Ideal (MvPolynomial ι ℂ)}
    (hZ : zeroLocus ℂ J = Z) (hf : ∀ z ∈ Z, Local Z z f) :
    ∃ F, Expression F ∧ ∀ z ∈ Z, F z = f z := by
  have he : denominators Z f = ⊤ := by
    apply empty_ideal
    intro z
    by_cases hz : z ∈ Z
    · obtain ⟨d,hd,h⟩ := hf z hz
      exact ⟨d,h,by rwa [aeval_eq_eval]⟩
    have hn : ¬∀ p ∈ J, aeval z p = 0 := by
      intro h
      exact hz (hZ ▸ mem_zeroLocus_iff.mpr h)
    push Not at hn
    obtain ⟨d,hd,hn⟩ := hn
    refine ⟨d,⟨_,Expression.constant 0,?_⟩,hn⟩
    intro w hw
    rw [← hZ] at hw
    rw [← aeval_eq_eval,mem_zeroLocus_iff.mp hw _ hd,zero_smul]
  obtain ⟨F,hF,h⟩ := (Ideal.eq_top_iff_one _).mp he
  exact ⟨F,hF,fun z hz ↦ by rw [h z hz,map_one,one_smul]⟩

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
