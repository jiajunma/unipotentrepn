import CombUnipotent.Annihilator.OrbitInput
import Mathlib.LinearAlgebra.Projection

/-!
# Lifting graded symbols from a left ideal into a cyclic filtration

Project each graded piece to a complement of the preceding image.
Only the spaces up to a specified bound have to be summed.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.PBW
open BMSZ.Theory.MixedBound BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Module MvPolynomial Wall
open scoped Classical Pointwise

namespace Cyclic
variable {R : Type} [Ring R] [Algebra ℂ R] (B : Filtered R)
    (M : Fibre R) (v : M.V)

def before (k : ℕ) := ((filtration B).space k).map (onVector M v)

def previous (k : ℕ) : End ℂ M.V :=
  (before B M v k).projection _ (before B M v k).exists_isCompl.choose_spec

theorem in_before (k : ℕ) (x : M.V) : previous B M v k x ∈ before B M v k :=
  Submodule.projection_apply_mem _ _

theorem prev_eq (k : ℕ) (x : M.V) (hx : x ∈ before B M v k) :
    previous B M v k x = x :=
  Submodule.projection_apply_of_mem_left _ hx

def takePart (k : ℕ) : (filtration B).sections →ₗ[ℂ] M.V :=
  ((LinearMap.id - previous B M v k).comp (onVector M v)).comp
    ((LinearMap.proj (R := ℂ) (φ := fun _ : ℕ ↦ R) (k+1)).comp (filtration B).sections.subtype)

def graded (k : ℕ) : (filtration B).Gr →ₗ[ℂ] M.V :=
  (filtration B).lower.liftQ (takePart B M v k) (by
    intro z hz
    apply LinearMap.mem_ker.mpr
    change onVector M v (z.val (k+1)) - previous B M v k (onVector M v (z.val (k+1))) = 0
    exact sub_eq_zero.mpr (prev_eq B M v k _ ⟨_,hz k,rfl⟩).symm)

theorem graded_zero (k : ℕ) :
    (graded_ideal B (relations M v)).restrictScalars ℂ ≤ (graded B M v k).ker := by
  rintro _ ⟨z,hz,rfl⟩
  apply LinearMap.mem_ker.mpr
  change onVector M v (z.val (k+1)) - previous B M v k (onVector M v (z.val (k+1))) = 0
  have e : onVector M v (z.val (k+1)) = 0 := hz _
  rw [e,map_zero,sub_zero]

def part (k : ℕ) : GradedQuotient B ⊥ →ₗ[ℂ] M.V :=
  ((graded_ideal B (⊥ : TwoSidedIdeal R).asIdeal).restrictScalars ℂ).liftQ (graded B M v k)
    (by
      intro x hx
      exact graded_zero B M v k ((graded_strict B).monotone
        (show (⊥ : TwoSidedIdeal R).asIdeal ≤ relations M v from bot_le) hx))

def lift (n : ℕ) : GradedQuotient B ⊥ →ₗ[ℂ] M.V :=
  ∑ k ∈ Finset.range (n+1), part B M v k

theorem lift_zero (n : ℕ) (p : Poly B.V)
    (hp : p • identity_symbol B ∈ graded_ideal B (relations M v)) :
    lift B M v n (observed B ⊥ p) = 0 := by
  rw [lift,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun k _ ↦ LinearMap.mem_ker.mp (graded_zero B M v k hp)

end Cyclic
end BMSZ.Counting.Continuation.AV.PBW
