import CombUnipotent.Annihilator.VermaCoordinates

/-! # Polynomial coordinates of every enveloping algebra word along a weight line
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

open Polynomial

variable {ι : Type} (b : Basis ι ℂ B.b)

theorem coefficients_tail (ν : B.Weight) (u : D.U) (l : List ι) :
    R.coefficients ν (u * word (fun i ↦ R.upper R.rho (b i)) l) =
      word (fun i ↦ (ν-R.rho) (B.pr (b i))) l • R.coefficients ν u := by
  induction l generalizing u with
  | nil => simp [word]
  | cons i l ih =>
    have he : R.upper R.rho (b i) = D.gen (b i).val := by
      rw [upper_eq,LieData.letter,sub_self,LinearMap.zero_apply,map_zero,sub_zero]
    rw [word_cons,word_cons,← mul_assoc,ih,he,R.coefficients_borel,smul_smul,mul_comm]

theorem coefficients_word (ν : B.Weight) (s : Multiset R.positive) (m : Multiset ι) :
    R.coefficients ν (R.splitBasis b R.rho (s,m)) =
      word (fun i ↦ (ν-R.rho) (B.pr (b i))) m.toList • Finsupp.single s 1 := by
  rw [R.split_eq, R.coefficients_tail, R.coefficients_lower]

theorem coefficients_polynomial (μ ν : B.Weight) (u : D.U)
    (L : Dual ℂ (Multiset R.positive →₀ ℂ)) :
    ∃ p : ℂ[X], ∀ t : ℂ, p.eval t = L (R.coefficients (μ + t • ν) u) := by
  let b := Basis.ofVectorSpace ℂ B.b
  have hu := (R.splitBasis b R.rho).mem_span u
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨s,m⟩,rfl⟩ := h
    obtain ⟨p,hp⟩ := R.borel_polynomial b μ ν m.toList
    refine ⟨p * C (L (Finsupp.single s 1)),fun t ↦ ?_⟩
    rw [eval_mul,eval_C,hp,R.coefficients_word,map_smul,smul_eq_mul]
  | zero => exact ⟨0,fun _ ↦ by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact ⟨p+q,fun t ↦ by rw [eval_add,hp,hq,map_add,map_add]⟩
  | smul c _ _ h =>
    obtain ⟨p,hp⟩ := h
    exact ⟨C c * p,fun t ↦ by rw [eval_mul,eval_C,hp,map_smul,map_smul,smul_eq_mul]⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots
