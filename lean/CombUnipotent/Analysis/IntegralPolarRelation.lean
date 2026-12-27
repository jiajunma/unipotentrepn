import CombUnipotent.Analysis.IntegralPolarPresentation

/-! # Local and global relations among module-valued polynomial sections -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
open Module MvPolynomial
open scoped Classical TensorProduct

variable {ι M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

variable {T : Type*} [AddCommGroup T] [Module ℂ T]
  {Z : Set (ι → ℂ)} {f g : (ι → ℂ) → M} {v w : T}
  {η : MvPolynomial ι ℂ →ₗ[ℂ] M →ₗ[ℂ] T}

variable {x : ι → ℂ}
def Relation (η : MvPolynomial ι ℂ →ₗ[ℂ] M →ₗ[ℂ] T) (Z : Set (ι → ℂ)) (x : ι → ℂ)
    (f : (ι → ℂ) → M) : Prop :=
  ∃ d : MvPolynomial ι ℂ, eval x d ≠ 0 ∧
    ∃ F, Presents η F 0 ∧ ∀ z ∈ Z, F z = eval z d • f z

theorem Presents.add_zero (h : Presents η f 0) (j : Presents η g 0) :
    Presents η (fun z ↦ f z + g z) 0 := by simpa only [_root_.add_zero] using h.add j

namespace Relation

theorem const_zero : Presents η (fun _ ↦ 0) 0 := by
  simpa using (Presents.pure (η := η) 1 (0:M))

theorem of_zero (h : ∀ z ∈ Z, f z = 0) : Relation η Z x f :=
  ⟨1,by simp,_,const_zero,fun z hz ↦ by rw [h z hz,smul_zero]⟩

theorem congr (h : Relation η Z x f) (he : ∀ z ∈ Z, f z = g z) : Relation η Z x g := by
  obtain ⟨d,hd,F,hF,hh⟩ := h
  exact ⟨d,hd,F,hF,fun z hz ↦ by rw [hh z hz,he z hz]⟩

theorem add (hη : Balanced η) (hf : Relation η Z x f) (hg : Relation η Z x g) :
    Relation η Z x (fun z ↦ f z + g z) := by
  obtain ⟨d,hd,F,hF,he⟩ := hf
  obtain ⟨e,he',G,hG,hh⟩ := hg
  refine ⟨d*e,by rw [map_mul]; exact mul_ne_zero hd he',_,(hF.multiply hη e).add_zero (hG.multiply hη d),?_⟩
  intro z hz
  rw [he z hz,hh z hz,map_mul,smul_add,smul_comm,mul_smul,mul_smul]

theorem multiply (hη : Balanced η) (hf : Relation η Z x f) (p : MvPolynomial ι ℂ) :
    Relation η Z x (fun z ↦ eval z p • f z) := by
  obtain ⟨d,hd,F,hF,he⟩ := hf
  exact ⟨d,hd,_,hF.multiply hη p,fun z hz ↦ by rw [he z hz,smul_comm]⟩

theorem cancel {p : MvPolynomial ι ℂ} (hp : eval x p ≠ 0)
    (hf : Relation η Z x (fun z ↦ eval z p • f z)) : Relation η Z x f := by
  obtain ⟨d,hd,F,hF,he⟩ := hf
  exact ⟨d*p,by rw [map_mul]; exact mul_ne_zero hd hp,F,hF,fun z hz ↦ by
    rw [map_mul,mul_smul]; exact he z hz⟩

def ideal (hη : Balanced η) (Z : Set (ι → ℂ)) (f : (ι → ℂ) → M) :
    Ideal (MvPolynomial ι ℂ) where
  carrier := {p | ∃ F, Presents η F 0 ∧ ∀ z ∈ Z, F z = eval z p • f z}
  zero_mem' := ⟨_,const_zero,by simp⟩
  add_mem' := by
    rintro d e ⟨F,hF,h⟩ ⟨G,hG,h'⟩
    exact ⟨_,hF.add_zero hG,fun z hz ↦ by rw [h z hz,h' z hz,map_add,add_smul]⟩
  smul_mem' := by
    rintro d e ⟨F,hF,h⟩
    exact ⟨_,hF.multiply hη d,fun z hz ↦ by rw [h z hz,smul_eq_mul,map_mul,mul_smul]⟩

theorem glue [Fintype ι] {J : Ideal (MvPolynomial ι ℂ)}
    (hZ : zeroLocus ℂ J = Z) (hη : Balanced η)
    (hf : ∀ z ∈ Z, Relation η Z z f) :
    ∃ F, Presents η F 0 ∧ ∀ z ∈ Z, F z = f z := by
  have he : ideal hη Z f = ⊤ := by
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
    refine ⟨d,⟨_,const_zero,?_⟩,hn⟩
    intro w hw
    rw [← hZ] at hw
    rw [← aeval_eq_eval,mem_zeroLocus_iff.mp hw _ hd,zero_smul]
  obtain ⟨F,hF,h⟩ := (Ideal.eq_top_iff_one _).mp he
  exact ⟨F,hF,fun z hz ↦ by rw [h z hz,map_one,one_smul]⟩

end Relation

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
