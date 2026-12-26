import CombUnipotent.JInduction.Central
import CombUnipotent.Specht.CutBranch

/-! # The signed action on homogeneous forms and its trace -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open Roots

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {d r s n : ℕ}

/-- Exponent vectors of total degree d. -/
abbrev Mon (I : Type) [Fintype I] (d : ℕ) := {a : I → ℕ // ∑ i, a i = d}

theorem exp_le (a : Mon I d) (i : I) : a.val i ≤ d :=
  (single_le_sum (f := a.val) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq a.prop

instance monFinite : Fintype (Mon I d) :=
  Fintype.ofInjective (fun a i ↦ (⟨a.val i, Nat.lt_succ_of_le (exp_le a i)⟩ : Fin (d+1)))
    (fun _ _ he ↦ Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun he i)))

abbrev Forms (I : Type) [Fintype I] (d : ℕ) := Mon I d → ℂ

def pull (a : Mon I d) (e : J ≃ I) : Mon J d :=
  ⟨a.val ∘ e, (Equiv.sum_comp e a.val).trans a.prop⟩

/-- The factor acquired by the monomial at the preimage of a. -/
def phaseAt (g : SignedPerm I) (a : Mon I d) : ℂ := ∏ i, g.ε i ^ (a.val (g.π i))

theorem phase_comp (g h : SignedPerm I) (a : Mon I d) :
    phaseAt (g*h) a = phaseAt g a * phaseAt h (pull a g.π) := by
  simp only [phaseAt, mul_sign, mul_perm, Perm.mul_apply, mul_pow, prod_mul_distrib]
  exact congrArg (· * phaseAt h (pull a g.π)) (Equiv.prod_comp h.π
    (fun i ↦ g.ε i ^ (a.val (g.π i))))

/-- Signed permutation of the variables of the homogeneous polynomial space. -/
def poly (I : Type) [Fintype I] (d : ℕ) : Representation ℂ (SignedPerm I) (Forms I d) where
  toFun g :=
    { toFun f a := phaseAt g a * f (pull a g.π)
      map_add' f k := funext fun a ↦ mul_add _ _ _
      map_smul' c f := funext fun a ↦ mul_left_comm _ c _ }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext a
    change phaseAt 1 a * f a = f a
    simp [phaseAt]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext a
    change phaseAt (g*h) a * f (pull (pull a g.π) h.π) =
      phaseAt g a * (phaseAt h (pull a g.π) * f (pull (pull a g.π) h.π))
    rw [phase_comp, mul_assoc]

theorem poly_apply (g : SignedPerm I) (f : Forms I d) (a : Mon I d) :
    poly I d g f a = phaseAt g a * f (pull a g.π) := rfl

def diagonal (g : SignedPerm I) (a : Mon I d) :=
  if pull a g.π = a then phaseAt g a else 0

theorem poly_trace (d : ℕ) (g : SignedPerm I) :
    (poly I d).character g = ∑ a : Mon I d, diagonal g a := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Mon I d)),
    Matrix.trace]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    poly_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rfl

def renameMon (e : I ≃ J) (d : ℕ) : Mon I d ≃ Mon J d where
  toFun a := pull a e.symm
  invFun a := pull a e
  left_inv a := Subtype.ext (funext fun i ↦ by simp [pull])
  right_inv a := Subtype.ext (funext fun j ↦ by simp [pull])

theorem renamed_poly (e : I ≃ J) (d : ℕ) (g : SignedPerm I) :
    (poly J d).character (rename e g) = (poly I d).character g := by
  rw [poly_trace, poly_trace]
  symm
  refine Fintype.sum_equiv (renameMon e d) _ _ fun a ↦ ?_
  have he (i : I) : (renameMon e d a).val (e i) = a.val i := by
    change a.val (e.symm (e i)) = _
    rw [e.symm_apply_apply]
  have hp : phaseAt g a = phaseAt (rename e g) (renameMon e d a) := by
    exact Fintype.prod_equiv e _ _ fun i ↦ by rw [rename_perm, rename_sign, he]
  have hm : pull (renameMon e d a) (rename e g).π = renameMon e d (pull a g.π) := by
    refine Subtype.ext (funext fun j ↦ ?_)
    obtain ⟨i,rfl⟩ := e.surjective j
    change (renameMon e d a).val ((rename e g).π (e i)) = a.val (g.π (e.symm (e i)))
    rw [rename_perm, he, e.symm_apply_apply]
  simp only [diagonal, hm, Equiv.apply_eq_iff_eq, hp]

theorem empty_poly [IsEmpty I] (g : SignedPerm I) :
    (poly I d).character g = if d = 0 then 1 else 0 := by
  rw [poly_trace]
  by_cases hd : d = 0
  · subst d
    let z : Mon I 0 := ⟨fun _ ↦ 0, by simp⟩
    have hz (a : Mon I 0) : a = z := Subtype.ext (funext fun i ↦ isEmptyElim i)
    rw [sum_eq_single_of_mem z (mem_univ z)]
    · simp only [diagonal, hz (pull z g.π), ite_true, phaseAt, Fintype.prod_empty]
    · exact fun t _ ht ↦ (ht (hz t)).elim
  · rw [ite_eq_right hd]
    refine sum_eq_zero fun a _ ↦ (hd ?_).elim
    simpa using a.prop.symm

end BMSZ.Counting.JInduction
