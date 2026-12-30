import CombUnipotent.AC.HomOperatorsCompact
import CombUnipotent.AC.HomPairedSum
import CombUnipotent.AC.HomModel

/-! # The opposite compact factor commutes with the whole matrix action -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical
open MvPolynomial Howe Howe.JointTest
open Analysis.SectionTen.Moment Fock
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N n : ℕ} {E K : Type} [AddCommGroup E] [Module ℂ E] [Monoid K]
  {H : ClassicalSpace E} (b : Darboux H (Fin N × Fin n))
  (s : Fin N → Bool) (t : Fin n → Bool)

theorem col_sum (g : blocks t) (i j : Fin N) (p : Poly (Fin N × Fin n)) :
    let W := JointTest.letters (polarize b (sameSign s t))
    let U := Motion.apply (cols s t g)
    U (∑ a, W (b.e (i,a)) (W (b.f (j,a)) p)) =
      ∑ a, W (b.e (i,a)) (W (b.f (j,a)) (U p)) := by
  have ha : (contragredient t g)ᵀ * direct t g = 1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] using
      congrArg Matrix.transpose (pair_dual g)
  have hb : contragredient t g * (direct t g)ᵀ = 1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] using
      congrArg Matrix.transpose (dual_pair g)
  exact paired_sum b (col_compatible s t) (dual_blocks g) (direct_blocks g) ha hb i j p

theorem row_sum (g : blocks s) (a c : Fin n) (p : Poly (Fin N × Fin n)) :
    let W := JointTest.letters (polarize b (sameSign s t))
    let U := Motion.apply (rows s t g)
    U (∑ i, W (b.e (i,a)) (W (b.f (i,c)) p)) =
      ∑ i, W (b.e (i,a)) (W (b.f (i,c)) (U p)) :=
  paired_sum b (row_compatible s t) (direct_blocks g) (dual_blocks g)
    (pair_dual g) (dual_pair g) a c p

variable [FiniteDimensional ℂ E]

theorem commute_left (π : K →* blocks t) (χ : K →* ℂ) (k : K) (i j : Fin N) :
    Commute (leftMap b (letters_ccr (polarize b (sameSign s t))) (generator i j))
      (source s t π χ k) := by
  apply commute_twist
  apply LinearMap.ext
  intro p
  let W := letters_ccr (polarize b (sameSign s t))
  let U := Motion.apply (cols s t (π k))
  change leftMap b W (generator i j) (U p) = U (leftMap b W (generator i j) p)
  rw [left_formula,left_formula,map_add]
  refine congrArg₂ (· + ·) (col_sum b s t (π k) i j p).symm ?_
  split <;> simp only [map_smul,map_zero]

theorem commute_right (π : K →* blocks s) (χ : K →* ℂ) (k : K) (a c : Fin n) :
    Commute (rightMap b (letters_ccr (polarize b (sameSign s t))) (generator a c))
      (target s t π χ k) := by
  apply commute_twist
  apply LinearMap.ext
  intro p
  let W := letters_ccr (polarize b (sameSign s t))
  let U := Motion.apply (rows s t (π k))
  change rightMap b W (generator a c) (U p) = U (rightMap b W (generator a c) p)
  rw [right_formula,right_formula,map_neg,map_add]
  apply congrArg Neg.neg
  refine congrArg₂ (· + ·) (row_sum b s t (π k) c a p).symm ?_
  split <;> simp only [map_smul,map_zero]

theorem commutes_left (π : K →* blocks t) (χ : K →* ℂ) (k : K)
    (x : Family.linear.U N) :
    Commute (leftMap b (letters_ccr (polarize b (sameSign s t))) x)
      (source s t π χ k) :=
  (commute_units (leftMap b (letters_ccr (polarize b (sameSign s t)))) _
    (fun i j ↦ (commute_left b s t π χ k i j).symm) x).symm

theorem commutes_right (π : K →* blocks s) (χ : K →* ℂ) (k : K)
    (x : Family.linear.U n) :
    Commute (rightMap b (letters_ccr (polarize b (sameSign s t))) x)
      (target s t π χ k) :=
  (commute_units (rightMap b (letters_ccr (polarize b (sameSign s t)))) _
    (fun i j ↦ (commute_right b s t π χ k i j).symm) x).symm

end BMSZ.AC.TypeA.HomCompact
