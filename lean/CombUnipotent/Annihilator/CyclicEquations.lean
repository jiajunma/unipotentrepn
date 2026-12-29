import CombUnipotent.Annihilator.CyclicLevels

/-!
# Finite polynomial coordinates for the symbol of a vector

Every point of the finite equations extends to the redundant symbol
coordinates and hence descends to the Lie dual. This uses only the
symbol comparison for the zero two-sided ideal.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.PBW
open BMSZ.Theory.MixedBound BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Module MvPolynomial Wall
open scoped Classical Pointwise

namespace Cyclic
variable {R : Type} [Ring R] [Algebra ℂ R] (B : Filtered R)
    (M : Fibre R) (v : M.V)

open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds.Weak

variable {r : ℕ} (b : Basis (Fin r) ℂ (Module.End ℂ B.V))

def symbolIdeal : Ideal (MvPolynomial (Fin r) ℂ) where
  carrier := {p | rename b.coord p • identity_symbol B ∈ graded_ideal B (relations M v)}
  zero_mem' := by
    change rename b.coord (0 : MvPolynomial (Fin r) ℂ) • identity_symbol B ∈ graded_ideal B (relations M v)
    rw [map_zero,zero_smul (Poly B.V) (identity_symbol B)]
    exact Submodule.zero_mem _
  add_mem' := by
    intro p q hp hq
    change rename b.coord (p+q) • identity_symbol B ∈ graded_ideal B (relations M v)
    rw [map_add,add_smul]
    exact Submodule.add_mem _ hp hq
  smul_mem' := by
    intro p q hq
    change rename b.coord (p*q) • identity_symbol B ∈ graded_ideal B (relations M v)
    rw [map_mul,mul_smul]
    exact Submodule.smul_mem _ _ hq

theorem symbol_iff (p : MvPolynomial (Fin r) ℂ) :
    p ∈ symbolIdeal B M v b ↔
      rename b.coord p • identity_symbol B ∈ graded_ideal B (relations M v) := Iff.rfl

theorem finiteMap_zero (n : ℕ) (p : MvPolynomial (Fin r) ℂ) (hp : p ∈ symbolIdeal B M v b) :
    finiteMap B M v b n p = 0 := lift_zero B M v n _ ((symbol_iff B M v b p).mp hp)

theorem smaller :
    graded_ideal B (⊥ : TwoSidedIdeal R).asIdeal ≤ graded_ideal B (relations M v) :=
  (graded_strict B).monotone bot_le

theorem extension (z : Fin r → ℂ) (hz : z ∈ zeroLocus ℂ (symbolIdeal B M v b)) :
    ∃ y : Coordinate B.V → ℂ, y ∘ b.coord = z ∧ y ∈ zeroes B ⊥ ∧
      ∀ p : Poly B.V, p • identity_symbol B ∈ graded_ideal B (relations M v) →
        eval y p = 0 := by
  let y := fun a : Coordinate B.V ↦ a (∑ i, z i • b i)
  have he : y ∘ b.coord = z := by
    funext i
    change b.coord i (∑ j, z j • b j) = z i
    rw [← b.equivFun_symm_apply,b.coord_equivFun_symm]
  have ha (p : Poly B.V) (hp : p • identity_symbol B ∈ graded_ideal B (relations M v)) :
      eval y p = 0 := by
    change ev (∑ i, z i • b i) p = 0
    rw [← expansion_eval]
    apply mem_zeroLocus_iff.mp hz
    rw [symbol_iff]
    have hh : rename b.coord (expansion b p) • identity_symbol B - p • identity_symbol B ∈
        (graded_ideal B (⊥ : TwoSidedIdeal R).asIdeal).restrictScalars ℂ :=
      (Submodule.Quotient.eq _).mp (expanded_observation B ⊥ b p)
    exact (Submodule.sub_mem_iff_left _ hp).mp (smaller B M v hh)
  refine ⟨y,he,fun p hp ↦ ha p ?_,ha⟩
  apply smaller B M v
  exact (Submodule.Quotient.mk_eq_zero
    ((graded_ideal B (⊥ : TwoSidedIdeal R).asIdeal).restrictScalars ℂ)).mp hp

end Cyclic
end BMSZ.Counting.Continuation.AV.PBW
