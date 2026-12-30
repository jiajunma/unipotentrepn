import CombUnipotent.AC.HomMix
import CombUnipotent.AC.HomPull

/-! # Covariance of both signed letters -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical
open MvPolynomial Howe Howe.JointTest
open Analysis.SectionTen.Moment Fock
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer

variable {ι E : Type} [Fintype ι] [dd : DecidableEq ι]
  [AddCommGroup E] [Module ℂ E] {H : ClassicalSpace E}
  (b : Darboux H ι) {σ : ι → Bool} {A B : Matrix ι ι ℂ}

omit dd in
theorem pull_variable (A : Matrix ι ι ℂ) (i : ι) (p : Poly ι) :
    Motion.apply A (X i * p) = ∑ j, A j i • (X j * Motion.apply A p) := by
  have h : Motion.apply A (X i) = Motion.coordinate A i := aeval_X _ _
  rw [map_mul,h]
  simp only [Motion.coordinate,Finset.sum_mul,smul_mul_assoc]

/-- The first letter transforms by the original matrix even where
it acts by negative differentiation. The second transforms dually. -/
theorem letters (ha : Respects σ A) (hb : Respects σ B)
    (h : Aᵀ * B = 1) (i : ι) (p : Poly ι) :
    let U := Motion.apply (mix σ A B)
    let W := JointTest.letters (polarize b σ)
    U (W (b.e i) p) = (∑ j, A j i • W (b.e j) (U p)) ∧
    U (W (b.f i) p) = (∑ j, B j i • W (b.f j) (U p)) := by
  have heq : dd = fun i j ↦ Classical.propDecidable (i = j) := Subsingleton.elim _ _
  subst dd
  dsimp only
  rw [(signed_letters b σ i p).1,(signed_letters b σ i p).2]
  have hp := pull_partial _ _ (mix_dual ha hb h) i p
  have hx := pull_variable (mix σ A B) i p
  by_cases hi : σ i = true
  · rw [ite_eq_left hi,ite_eq_left hi,hx,hp]
    constructor
    · apply Finset.sum_congr rfl
      intro j _
      simp only [mix,Matrix.of_apply,ite_eq_left hi]
      by_cases ht : σ j = σ i
      · rw [(signed_letters b σ j _).1,ite_eq_left (ht.trans hi)]
      rw [ha j i ht,zero_smul,zero_smul]
    · apply Finset.sum_congr rfl
      intro j _
      simp only [mix,Matrix.of_apply,ite_eq_left hi]
      by_cases ht : σ j = σ i
      · rw [(signed_letters b σ j _).2,ite_eq_left (ht.trans hi)]
      rw [hb j i ht,zero_smul,zero_smul]
  rw [ite_eq_right hi,ite_eq_right hi,map_neg,hp,hx,← Finset.sum_neg_distrib]
  constructor
  · apply Finset.sum_congr rfl
    intro j _
    simp only [mix,Matrix.of_apply,ite_eq_right hi]
    by_cases ht : σ j = σ i
    · rw [(signed_letters b σ j _).1,ite_eq_right (fun he ↦ hi (ht.symm.trans he)),smul_neg]
    rw [ha j i ht,zero_smul,zero_smul,neg_zero]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [mix,Matrix.of_apply,ite_eq_right hi]
    by_cases ht : σ j = σ i
    · rw [(signed_letters b σ j _).2,ite_eq_right (fun he ↦ hi (ht.symm.trans he))]
    rw [hb j i ht,zero_smul,zero_smul]

end BMSZ.AC.TypeA.HomCompact
