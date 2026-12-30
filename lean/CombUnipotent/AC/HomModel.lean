import CombUnipotent.AC.HomOperators

/-!
# Passage from the all-creation representation to every signature

Both maps land in the generated subalgebra. Use the comparison on its
letters to transfer an equality of words. This step requires no
cyclicity assumption on the signed model.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Module MvPolynomial Howe Howe.JointTest
open Analysis.SectionTen.Moment Fock
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open Complex (I)
open scoped Classical

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N n : ℕ} {E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {H : ClassicalSpace E} (b : Darboux H (Fin N × Fin n))
  {ρ : E →ₗ[ℂ] End ℂ V} (h : Quantization.CCR H ρ)

def leftMap : Family.linear.U N →ₐ[ℂ] End ℂ V :=
  (weyl h).algebra.val.comp (leftAct b h)

def rightMap : Family.linear.U n →ₐ[ℂ] End ℂ V :=
  (weyl h).algebra.val.comp (rightAct b h)

theorem left_formula (i j : Fin N) (p : V) :
    leftMap b h (generator i j) p =
      (∑ a, ρ (b.e (i,a)) (ρ (b.f (j,a)) p)) +
        if i = j then ((n:ℂ)/2) • p else 0 := by
  rw [leftMap,AlgHom.comp_apply,left_unit,map_add,map_sum]
  simp only [map_mul,LinearMap.add_apply,LinearMap.sum_apply,End.mul_apply]
  congr 1
  unfold halfTrace
  split <;> simp only [map_smul,map_one,map_zero,LinearMap.smul_apply,End.one_apply,
    LinearMap.zero_apply]

theorem right_formula (a c : Fin n) (p : V) :
    rightMap b h (generator a c) p =
      -((∑ i, ρ (b.e (i,c)) (ρ (b.f (i,a)) p)) +
        if c = a then ((N:ℂ)/2) • p else 0) := by
  rw [rightMap,AlgHom.comp_apply,right_unit,map_neg,map_add,map_sum]
  simp only [map_mul,LinearMap.neg_apply,LinearMap.add_apply,LinearMap.sum_apply,End.mul_apply]
  congr 2
  unfold halfTrace
  split <;> simp only [map_smul,map_one,map_zero,LinearMap.smul_apply,End.one_apply,
    LinearMap.zero_apply]

variable [FiniteDimensional ℂ E]

theorem polynomial_left (i j : Fin N) (p : Poly (Fin N × Fin n)) :
    leftMap b (letters_ccr b) (generator i j) p =
      (∑ a, X (i,a) * pderiv (j,a) p) +
        if i = j then ((n:ℂ)/2) • p else 0 := by
  rw [left_formula]
  simp only [letters_e,letters_f]

theorem polynomial_right (a c : Fin n) (p : Poly (Fin N × Fin n)) :
    rightMap b (letters_ccr b) (generator a c) p =
      -((∑ i, X (i,c) * pderiv (i,a) p) +
        if c = a then ((N:ℂ)/2) • p else 0) := by
  rw [right_formula]
  simp only [letters_e,letters_f]

section Change
variable {W : Type} [AddCommGroup W] [Module ℂ W]
  [Nontrivial V] [Nontrivial W]
  {σ : E →ₗ[ℂ] End ℂ W} (k : Quantization.CCR H σ)

theorem compare_left (x : Family.linear.U N) :
    compareWeyl h k (leftAct b h x) = leftAct b k x := by
  suffices he : (compareWeyl h k).toAlgHom.comp (leftAct b h) = leftAct b k from
    DFunLike.congr_fun he x
  apply matrix_ext
  intro i j
  change compareWeyl h k (leftAct b h (generator i j)) = _
  rw [left_unit,left_unit,map_add,map_sum]
  simp only [map_mul,zLetter,dLetter,compare_letter,halfTrace]
  split <;> simp only [map_smul,map_one,map_zero]

theorem compare_right (x : Family.linear.U n) :
    compareWeyl h k (rightAct b h x) = rightAct b k x := by
  suffices he : (compareWeyl h k).toAlgHom.comp (rightAct b h) = rightAct b k from
    DFunLike.congr_fun he x
  apply matrix_ext
  intro a c
  change compareWeyl h k (rightAct b h (generator a c)) = _
  rw [right_unit,right_unit,map_neg,map_add,map_sum]
  simp only [map_mul,zLetter,dLetter,compare_letter,halfTrace]
  split <;> simp only [map_smul,map_one,map_zero]

end Change

theorem polynomial_transfer (x : Family.linear.U N) (y : Family.linear.U n)
    (hp : leftMap b (letters_ccr b) x = rightMap b (letters_ccr b) y) :
    leftAct b h x = rightAct b h y := by
  rcases subsingleton_or_nontrivial V with hs | hs
  · apply Subtype.ext
    exact Subsingleton.elim _ _
  have he : leftAct b (letters_ccr b) x = rightAct b (letters_ccr b) y :=
    Subtype.ext hp
  rw [← compare_left b (letters_ccr b) h x,← compare_right b (letters_ccr b) h y,he]

theorem signed_transfer (s : Fin N → Bool) (t : Fin n → Bool)
    (x : Family.linear.U N) (y : Family.linear.U n)
    (hp : leftMap b (letters_ccr b) x = rightMap b (letters_ccr b) y) :
    let k := letters_ccr (polarize b (sameSign s t))
    leftMap b k x = rightMap b k y :=
  congrArg Subtype.val (polynomial_transfer b _ x y hp)

end BMSZ.AC.TypeA
