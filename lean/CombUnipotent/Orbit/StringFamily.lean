import CombUnipotent.Orbit.StringShift
import CombUnipotent.Orbit.OrthogonalFamily
import CombUnipotent.Orbit.RowModel

/-! # Realizing all prescribed row spaces at once -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace StringSpace BMSZ.Orbit.OrthogonalFamily

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {l : ℕ}

/-- The two signs for the multiplicity spaces in (9.6). -/
structure StringFamily (C : ClassicalSpace V) (l : ℕ) where
  M : Fin l → RowModel
  d : ∀ i, C.d * (-1)^i.val = (M i).space.d
  square : ∀ i, C.ε * C.d = (M i).space.ε * (M i).space.d

namespace StringFamily
variable (A : StringFamily C l)

abbrev row (i : Fin l) := Fin (i.val+1) → (A.M i).V
abbrev module := (i : Fin l) → A.row i

theorem dot (i : Fin l) : (StringSpace.space (A.M i).space i.val).d = C.d := by
  change (A.M i).space.d * (-1)^i.val = _
  rw [← A.d,mul_assoc,signs,mul_one]

theorem sign (i : Fin l) : (StringSpace.space (A.M i).space i.val).ε = C.ε := by
  change (A.M i).space.ε * (-1)^i.val = _
  have h := A.square i
  rw [← A.d,mul_comm C.d ((-1)^i.val),← mul_assoc] at h
  exact mul_right_cancel₀ (show C.d ≠ 0 from fun he ↦ by
    have := C.d_sq; simp [he] at this) h.symm

def family : OrthogonalFamily C A.row :=
  ⟨fun i ↦ StringSpace.space (A.M i).space i.val,A.sign,A.dot⟩

def X : Module.End ℂ A.module := sumMap fun i ↦ shift i.val

theorem element : RealElement A.family.space A.X :=
  A.family.element fun i ↦ StringSpace.element (A.M i).space i.val

def bottom (i : Fin l) : (A.M i).V →ₗ[ℂ] A.module :=
  (LinearMap.single ℂ A.row i).comp (slot (Fin.last i.val))

theorem killed (i : Fin l) (x : (A.M i).V) : A.bottom i x ∈ ker (A.X ^ (i.val+1)) := by
  rw [mem_ker,X,bottom,comp_apply,LinearMap.single_apply,pow_single]
  simp only [StringSpace.killed,Pi.single_zero]

theorem form (i : Fin l) (x y : (A.M i).V) :
    (A.element.form i.val).B (A.bottom i x) (A.bottom i y) = (A.M i).space.H x y := by
  rw [RealElement.form_apply,X,bottom,comp_apply,comp_apply,LinearMap.single_apply,
    LinearMap.single_apply,primitive_single]
  exact StringSpace.form (A.M i).space i.val x y

theorem bound (i : Fin l) (δ : ℝ) :
    ((zero_real (A.M i).space).form 0).index δ ⊤ ≤
      (A.element.form i.val).index δ (ker (A.X^(i.val+1))) := by
  apply Hermitian.monotone δ (A.bottom i) (fun x _ ↦ A.killed i x)
  intro x _
  rw [Hermitian.val,Hermitian.val,A.form,RealElement.form_apply,primitive_zero]

theorem dominates (i : Fin l) : (A.M i).space.gradingSignature ≤ A.element.pair i.val := by
  rw [← (zero_real (A.M i).space).total_zero]
  exact ⟨A.bound i 1,A.bound i (-1)⟩

theorem nilpotent : A.X ^ l = 0 :=
  (StandardString.compare_of_le (D := fun i ↦ (A.M i).space) A.element A.dominates
    (decomposition_size (LinearEquiv.refl ℂ A.module))).1

theorem read : A.element.read l = List.ofFn fun i ↦ (A.M i).space.gradingSignature :=
  StandardString.read_eq_of_le (D := fun i ↦ (A.M i).space) A.element A.dominates
    (LinearEquiv.refl ℂ A.module)

end StringFamily
end BMSZ.Orbit
