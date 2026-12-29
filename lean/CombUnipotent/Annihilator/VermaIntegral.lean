import CombUnipotent.Annihilator.VermaSpecialization
import CombUnipotent.Annihilator.VermaSlices
import CombUnipotent.Annihilator.PositiveInduction

/-! # The positive integral embedding theorem for all roots
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem integral_primitive (b : R.positive) : R.integralPrimitive b := by
  refine R.induct_positive R.integralPrimitive ?_ ?_ b
  · intro a ν k hk
    exact R.simple_primitive ν a k hk
  intro a c hne hc ν k hk
  obtain ⟨d,t,ht,h⟩ := R.infinite_primitive a c hne hc ν k hk
  rw [R.reflect_apply,hk]
  exact R.primitive_specialize ν d _ t ht h

theorem integral_embedding (ν : B.Weight) (b : R.positive) (k : ℕ)
    (hk : ν (R.coroot b.val) = (k : ℂ) + 1) :
    ∃ f : (R.presented (R.reflect b ν)).V →ₗ[ℂ] (R.presented ν).V, Function.Injective f ∧
      ∀ a y, f ((R.presented (R.reflect b ν)).d a y) = (R.presented ν).d a (f y) :=
  R.embedding (R.integral_primitive b ν k hk)

end BMSZ.Counting.Continuation.AV.Flag.Roots
