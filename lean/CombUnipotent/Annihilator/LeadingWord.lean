import CombUnipotent.Annihilator.PrimitiveWord

/-! # Linear tests on the highest filtered degree of shifted words -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.LieData
open Module LieAlgebra LieModule
open scoped Classical

variable (D : LieData)

variable {I : Type} (X : I → D.L) (a : I → ℂ)

def shifted (i : I) := D.letter (X i) (a i)

theorem convolve_short (f g : Dual ℂ D.U) (l : List I)
    (hz : ∀ p : List I, p.length < l.length → g (word (D.shifted X a) p) = 0) :
    D.convolve f g (word (D.shifted X a) l) = f 1 * g (word (D.shifted X a) l) := by
  induction l generalizing f g with
  | nil => exact D.convolve_one _ _
  | cons i l ih =>
    rw [word_cons,shifted,D.convolve_step,ih _ g (fun p h ↦ hz p (by simp; omega)),
      hz l (by simp),mul_zero,zero_add]
    refine ih f _ ?_
    intro p h
    exact hz (i::p) (by simp only [List.length_cons] at *; omega)

theorem convolve_next (f g : Dual ℂ D.U) (hf : f 1 = 0) (c : ℂ) (l : List I)
    (hz : ∀ p : List I, p.length + 1 < l.length → g (word (D.shifted X a) p) = 0)
    (ht : ∀ p : List I, p.length + 1 = l.length →
      g (word (D.shifted X a) p) = c * (p.map fun i ↦ f (D.gen (X i))).prod) :
    D.convolve f g (word (D.shifted X a) l) =
      (l.length : ℂ) * c * (l.map fun i ↦ f (D.gen (X i))).prod := by
  induction l generalizing g c with
  | nil => rw [show word (D.shifted X a) [] = 1 from rfl,D.convolve_one,hf]; simp
  | cons i l ih =>
    let g' := D.prefixDual g (D.shifted X a i)
    have he := ih g' (c * f (D.gen (X i))) (fun p h ↦ hz (i::p) (by simp only [List.length_cons] at *; omega)) (by
      intro p h
      have e := ht (i::p) (by simp only [List.length_cons] at *; omega)
      rw [List.map_cons,List.prod_cons,← mul_assoc] at e
      exact e)
    have hs := D.convolve_short X a (D.prefixDual f (D.gen (X i))) g l
      (fun p h ↦ hz p (by simp only [List.length_cons] at *; omega))
    rw [ht l rfl,show D.prefixDual f (D.gen (X i)) 1 = f (D.gen (X i))
      from congrArg f (mul_one _)] at hs
    rw [word_cons,shifted,D.convolve_step,hs]
    change _ + D.convolve f g' _ = _
    rw [he,List.map_cons,List.prod_cons,List.length_cons,Nat.cast_succ]
    ring

/-- This dual vector kills shorter words and returns the product
of the unshifted linear symbols, multiplied by n factorial. -/
theorem top_test (h : D.Reductive) (F : Dual ℂ D.L) (n : ℕ) :
    ∃ g : Dual ℂ D.U,
      (∀ p : List I, p.length < n → g (word (D.shifted X a) p) = 0) ∧
      ∀ p : List I, p.length = n → g (word (D.shifted X a) p) =
        (n.factorial : ℂ) * (p.map fun i ↦ F (X i)).prod := by
  obtain ⟨f,hf,hF⟩ := D.first_jet h F
  induction n with
  | zero =>
    refine ⟨D.augmentation,fun p hp ↦ (Nat.not_lt_zero _ hp).elim,fun p hp ↦ ?_⟩
    rw [List.length_eq_zero_iff.mp hp]
    simp [word]
  | succ n ih =>
    obtain ⟨g,hz,ht⟩ := ih
    refine ⟨D.convolve f g,fun p hp ↦ ?_,fun p hp ↦ ?_⟩
    · rw [D.convolve_short X a f g p (fun q hq ↦ hz q (by omega)),hf,zero_mul]
    · have hs := D.convolve_next X a f g hf (n.factorial : ℂ) p
        (fun q hq ↦ hz q (by omega)) (fun q hq ↦ by simpa only [hF] using ht q (by omega))
      simpa only [hp,hF,Nat.factorial_succ,Nat.cast_mul] using hs

end BMSZ.Counting.Continuation.AV.LieData
