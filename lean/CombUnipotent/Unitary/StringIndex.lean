import CombUnipotent.Unitary.StringForm

/-! # The prescribed row signatures bound the primitive indices from below -/

noncomputable section

namespace BMSZ.TypeA.Induction.String
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.StringSpace
open BMSZ.Orbit.OrthogonalFamily Module LinearMap
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Q : Hermitian V} {n l : ℕ}

/-- Orthogonal real forms give every required multiplicity signature,
including an empty multiplicity space for skipped lengths. -/
def basic (z : Signs) := RowModel.model .B z

theorem basic_signature (z : Signs) : (basic z).space.gradingSignature = z :=
  RowModel.signature (s := .B) (by simp [RowOK,oddFree,quaternionic])

def form (M : RowModel) := (zero_real M.space).form 0

theorem regular (M : RowModel) (x : M.V) (h : ∀ y, (form M).B x y = 0) : x = 0 := by
  have hx : x ∈ (form M).rad ⊤ := ⟨trivial,fun y _ ↦ h y⟩
  rw [form,RealElement.rad_top,mem_ker,pow_zero,one_apply_eq_self] at hx
  exact hx

variable (M : Fin l → RowModel)

abbrev part (i : Fin l) := Fin (i.val+1) → (M i).V
abbrev space := (i : Fin l) → part M i

def H : Hermitian (space M) := orthogonal (fun i ↦ chain (form (M i)) i.val)
def X : Module.End ℂ (space M) := sumMap fun i ↦ shift i.val

theorem model : Adjoint (H M) (X M) :=
  sum_adj _ _ (fun i ↦ adjoint (regular (M i)) i.val)

def bottom (i : Fin l) : (M i).V →ₗ[ℂ] space M :=
  (LinearMap.single ℂ (part M) i).comp (slot (Fin.last i.val))

theorem killed (i : Fin l) (x : (M i).V) : bottom M i x ∈ ker (X M ^ (i.val+1)) := by
  rw [mem_ker,X,bottom,comp_apply,LinearMap.single_apply,pow_single]
  simp only [StringSpace.killed,Pi.single_zero]

theorem primitive_entry (i : Fin l) (x y : (M i).V) :
    ((model M).form i.val).B (bottom M i x) (bottom M i y) = (form (M i)).B x y := by
  rw [Adjoint.form_apply,X,H,bottom,comp_apply,comp_apply,LinearMap.single_apply,
    LinearMap.single_apply,pow_single,single,Pi.single_eq_same]
  exact endpoint_form x y

theorem bound (i : Fin l) (δ : ℝ) :
    (form (M i)).index δ ⊤ ≤
      ((model M).form i.val).index δ (ker (X M ^ (i.val+1))) := by
  apply Hermitian.monotone δ (bottom M i) (fun x _ ↦ killed M i x)
  intro x _
  rw [Hermitian.val,Hermitian.val,primitive_entry]

theorem dominates (i : Fin l) : (M i).space.gradingSignature ≤ (model M).pair i.val := by
  rw [← (zero_real (M i).space).total_zero]
  exact ⟨bound M i 1,bound M i (-1)⟩

end BMSZ.TypeA.Induction.String
