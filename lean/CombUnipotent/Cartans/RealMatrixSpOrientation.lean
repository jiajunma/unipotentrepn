import CombUnipotent.Cartans.RealMatrixSpColors

/-! # Orienting compact lines for the two square signs -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open Regular Standard Sum
variable {C : ClassicalSpace V}
namespace Element
variable (R : Element C)

def priority (i : R.Weight) : ℕ := if R.hasPhase i Complex.I then 0 else 1

def key (i : R.Weight) :=
  toLex (R.priority i,Fintype.equivFin R.Weight i)

abbrev order : LinearOrder R.Weight :=
  LinearOrder.lift' R.key fun _ _ h ↦
    (Fintype.equivFin R.Weight).injective (congrArg (fun x ↦ (ofLex x).2) h)

theorem forward (hd : C.d = -1) (i : R.Weight) (hi : i.val.re = 0)
    (hm : R.priority i ≤ R.priority (R.partner i)) : R.hasPhase i Complex.I := by
  obtain ⟨c,hc,hs⟩ := R.L_compact i hi
  have hs' : c^2 = Complex.I^2 := by rw [pow_two,hs,hd,Complex.I_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs' with h|h
  · subst c; exact hc
  · subst c
    have hh : R.hasPhase (R.partner i) Complex.I := by
      simpa using R.phase_partner (c := -Complex.I) (i := i) hc
    by_contra hn
    simp [priority,hh,hn] at hm

theorem color_phase (hd : C.d = 1) (i : R.Weight) (hi : i.val.re = 0) :
    R.hasPhase i (R.color i) := by
  obtain ⟨c,hc,hs⟩ := R.L_compact i hi
  rw [hd] at hs
  unfold color
  by_cases hu : R.hasPhase i 1
  · rw [ite_eq_left ⟨hi,hd,hu⟩]
    exact hu
  · have h := (mul_self_eq_one_iff.mp hs).resolve_left (fun e ↦ hu (e ▸ hc))
    rw [ite_eq_right (fun w ↦ hu w.2.2),← h]
    exact hc

end Element

end BMSZ.Counting.RealMatrix.Regular
