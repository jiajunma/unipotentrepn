import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Filtration
import CombUnipotent.Analysis.IntegralFibreLocal

/-! # Differentiating radicals in characteristic zero -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Jacobian
open Module LinearMap MvPolynomial

variable {R : Type*} [CommRing R] [Algebra ℂ R] {I : Ideal R}
  {D : Derivation ℂ R R} {f g : R}

def Stable (I : Ideal R) (D : Derivation ℂ R R) : Prop := ∀ f ∈ I, D f ∈ I

theorem cancel_nat (n : ℕ) (hn : n ≠ 0) (h : (n:R) * f ∈ I) : f ∈ I := by
  have he : algebraMap ℂ R ((n:ℂ)⁻¹) * (n:R) = 1 := by
    rw [← map_natCast (algebraMap ℂ R) n,← map_mul,inv_mul_cancel₀ (by exact_mod_cast hn),map_one]
  have hh := I.mul_mem_left (algebraMap ℂ R ((n:ℂ)⁻¹)) h
  rwa [← mul_assoc,he,one_mul] at hh

theorem Stable.aux (h : Stable I D) (hf : f ∈ I.radical) (n : ℕ)
    (hg : f^n * g ∈ I) : D f * g ∈ I.radical := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero,one_mul] at hg
    exact I.radical.mul_mem_left _ (Ideal.le_radical hg)
  | succ n ih =>
    have ha : f^n * (((n+1:ℕ):R) * (D f * g) + f * D g) ∈ I := by
      convert h _ hg using 1
      rw [D.leibniz,D.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,smul_eq_mul,
        smul_eq_mul,nsmul_eq_mul,pow_succ]
      ring
    have hb := ih ha
    rw [mul_add] at hb
    have hc := I.radical.sub_mem hb
      (I.radical.mul_mem_left (D f) (I.radical.mul_mem_right (D g) hf))
    rw [add_sub_cancel_right,mul_left_comm] at hc
    have hd := I.radical.mul_mem_right g (cancel_nat (n+1) (Nat.succ_ne_zero _) hc)
    rw [← Ideal.radical_idem]
    exact ⟨2,by convert hd using 1; ring⟩

theorem Stable.radical (h : Stable I D) : Stable I.radical D := by
  intro f hf
  obtain ⟨n,hn⟩ := hf
  simpa using h.aux (f := f) ⟨n,hn⟩ n (g := 1) (by rwa [mul_one])

end BMSZ.Analysis.SectionTen.Moment.Jacobian
