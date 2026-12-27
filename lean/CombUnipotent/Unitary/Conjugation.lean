import CombUnipotent.Unitary.UnitaryFamily

/-! # Real structures on an arbitrary nonsingular Hermitian space -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace HomModel
open scoped TensorProduct
open Moment

/-- An antilinear involution preserving the real part of the form.
This is auxiliary and does not change the tensor action in §12.2. -/
structure RealBasis (R : Hermitian W) where
  j : W →ₗ⋆[ℂ] W
  twice : ∀ x, j (j x) = x
  anti : ∀ x y, R.B (j x) (j y) = conj (R.B x y)

def model (z : Signs) : RealBasis (String.form (String.basic z)) where
  j := (String.basic z).space.J
  twice x := by
    rw [ClassicalSpace.J_sq,show (String.basic z).space.ε * (String.basic z).space.d = 1 from
      (RowModel.type .B z).square,one_smul]
  anti x y := by
    rw [String.form,RealElement.form_J,show (String.basic z).space.d = 1 from rfl,
      pow_zero,one_mul,one_mul]

def RealBasis.transport (b : RealBasis Q) {f : V ≃ₗ[ℂ] W} (h : Isometry.Preserves Q R f) :
    RealBasis R where
  j := f.toLinearMap.comp (b.j.comp f.symm.toLinearMap)
  twice x := by simp [b.twice]
  anti x y := by
    simp only [comp_apply,LinearEquiv.coe_toLinearMap,h _ _,b.anti]
    rw [← h,f.apply_symm_apply,f.apply_symm_apply]

theorem exists_real_basis [FiniteDimensional ℂ W] (h : Isometry.Regular R) :
    Nonempty (RealBasis R) := by
  let z := R.indices ⊤
  let H := String.form (String.basic z)
  have hs : H.indices ⊤ = z :=
    ((zero_real (String.basic z).space).total_zero).trans (String.basic_signature z)
  obtain ⟨f,hf⟩ := (Isometry.classify (Q := H) (String.regular _) h).mpr hs
  exact ⟨(model z).transport hf⟩

end HomModel

end BMSZ.TypeA.Induction
