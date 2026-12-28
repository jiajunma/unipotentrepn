import CombUnipotent.Theory.GoodIntegralOscillatorLadderSource

/-! # Compact symplectic changes of axes preserve every real creation grade -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Ladder
open Real Finset Module
open Complex (I)
open Moment.Fock
open scoped SchwartzMap
variable {n : ℕ}

theorem creation_generator (q p : Coord n) (u : Model n) :
    -(generator q p u + I • generator (-p) q u) = up q u - I • up p u := by
  have hn : position (-p) u = -position p u := by
    ext x
    change position (-p) u x = -(position p u x)
    rw [position_apply,position_apply,map_neg,mul_neg]
  change -(position q u + momentum p u + I • (position (-p) u + momentum q u)) = _
  rw [hn,up_eq,up_eq]
  have h := congrArg (· • momentum p u) Complex.I_sq
  linear_combination (norm := module) -h

variable {T : Implementer n} (h : T.UnitaryFrame)

include h

theorem creation_unitary (v : Coord n) (u : Model n) :
    ∃ q p, up v (T.op u) = T.op (up q u - I • up p u) := by
  obtain ⟨q,p,hq,hp⟩ := h v
  refine ⟨q,p,?_⟩
  rw [← creation_generator,up_eq,
    T.derived _ _ hq _ (position_deriv _ _),T.derived _ _ hp _ (momentum_deriv _ _),
    map_neg,map_add,map_smul]

theorem lift_word (r : ℕ) (j : Fin r → Fin n) :
    ∃ u ∈ grade n r, T.op u = word n r j := by
  induction r with
  | zero =>
    obtain ⟨z,hz,he⟩ := T.vacuum h
    have hn : z ≠ 0 := by intro hc; simp [hc] at hz
    refine ⟨z⁻¹ • Vacuum.vector n,Submodule.smul_mem _ _ vacuum_mem,?_⟩
    rw [word,map_smul,he,inv_smul_smul₀ hn]
  | succ r ih =>
    obtain ⟨u,hu,he⟩ := ih (Fin.tail j)
    obtain ⟨v,w,hv⟩ := creation_unitary h (axis (j 0)) u
    refine ⟨_,Submodule.sub_mem _ (up_mem hu v) (Submodule.smul_mem _ I (up_mem hu w)),?_⟩
    rw [← hv,he,word]

theorem rotate_grade (r : ℕ) : grade n r =
    (grade n r).map T.op.toLinearEquiv.toLinearMap := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (Submodule.finrank_map_le _ _)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  exact lift_word h r j

theorem unitary_mem {r : ℕ} {u : Model n} (hu : u ∈ grade n r) :
    T.op u ∈ grade n r := by
  rw [rotate_grade h r]
  exact Submodule.mem_map_of_mem hu

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
