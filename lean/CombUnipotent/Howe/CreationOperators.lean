import CombUnipotent.Analysis.IntegralFockGenerator
import CombUnipotent.Theory.GoodIntegralOscillatorLadderCompact

/-!
# The complex creation operators and the real creation words

In an adapted frame the real quarter turn acts by minus the complex
structure. The plus phase of the complexified generator therefore
gives the negative of the ladder creation operator on the first axis.
-/

noncomputable section
namespace BMSZ.Howe
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Theory.GoodIntegral.OscillatorChoice.Rallis.Ladder
open Complex (I)

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {C : ClassicalSpace E} (F : Adapted C n)

def positivePart (C : ClassicalSpace E) : Module.End ℂ E :=
  1 - I • C.L

theorem positive_eigen (hd : C.d = -1) (v : E) :
    C.L (positivePart C v) = I • positivePart C v := by
  change C.L (v - I • C.L v) = I • (v - I • C.L v)
  rw [map_sub, map_smul, C.L_sq, hd, neg_one_smul, smul_neg, sub_neg_eq_add,
    smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]

theorem positive_op (x : Phase n) (u : Model n) :
    op F (positivePart C (F.vec x)) u =
      -(up (Symplectic.point x 0).q u - I • up (Symplectic.point x 0).p u) := by
  have h : positivePart C (F.vec x) = F.vec x + I • F.vec (turn n x) := by
    rw [F.vec_turn, smul_neg, ← sub_eq_add_neg]
    rfl
  rw [h, map_add, map_smul, op_vec, op_vec, ← creation_generator, neg_neg]
  rfl

theorem positive_axis (v : Coord n) (u : Model n) :
    op F (positivePart C (F.vec (Symplectic.join v 0))) u = -up v u := by
  rw [positive_op, point_join]
  change -(up v u - I • up 0 u) = _
  rw [show up 0 u = 0 from map_zero (raise u), smul_zero, sub_zero]

theorem positive_raises {r : ℕ} {u : Model n} (hu : u ∈ grade n r)
    (w : E) (hw : C.L w = I • w) : op F w u ∈ grade n (r+1) := by
  have hs (x : Phase n) : op F (positivePart C (F.vec x)) u ∈ grade n (r+1) := by
    rw [positive_op]
    exact Submodule.neg_mem _ (Submodule.sub_mem _ (up_mem hu _)
      (Submodule.smul_mem _ _ (up_mem hu _)))
  have he : positivePart C w = (2 : ℂ) • w := by
    change w - I • C.L w = _
    rw [hw, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, two_smul]
  apply ((grade n (r+1)).smul_mem_iff (two_ne_zero (α := ℂ))).mp
  rw [← LinearMap.smul_apply, ← map_smul, ← he]
  obtain ⟨x, y, rfl⟩ := split_vec F w
  rw [map_add, map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  exact Submodule.add_mem _ (hs x) (Submodule.smul_mem _ I (hs y))

end BMSZ.Howe
