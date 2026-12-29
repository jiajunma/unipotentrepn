import CombUnipotent.Symmetric.MarkedSheetHomeo
import CombUnipotent.Symmetric.MarkedGenuine
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Principal logarithms on a neighborhood of the identity of each Cartan torus -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Filter Topology ContDiff
open scoped ComplexConjugate Real

variable {n : ℕ} {x : Marked n} {u : Bool}

def RightEntries (z : x.torus u) : Prop := ∀ i, 0 < (values z i).re

theorem right_entries_nhds (x : Marked n) (u : Bool) :
    ∀ᶠ z : x.torus u in 𝓝 1, RightEntries z := by
  apply eventually_all.mpr
  intro i
  have h : Continuous fun z : x.torus u ↦ (values z i).re :=
    (x.valueChar_continuous u i).re
  exact (isOpen_lt continuous_const h).mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)

theorem log_partner {z : x.torus u} (hz : RightEntries z) (i : Fin n) :
    Complex.log (values z (x.partner i)) =
      if u then -conj (Complex.log (values z i)) else conj (Complex.log (values z i)) := by
  have h : (values z i).arg ≠ π :=
    fun e ↦ (Complex.arg_eq_pi_iff.mp e).1.not_ge (hz i).le
  have hc : (conj (values z i)).arg ≠ π :=
    fun e ↦ (Complex.arg_eq_pi_iff.mp e).1.not_ge (hz i).le
  rw [values_partner]
  split
  · rw [Complex.log_inv _ hc, Complex.log_conj _ h]
  · exact Complex.log_conj _ h

def logEntries {z : x.torus u} (hz : RightEntries z) : x.motions u :=
  ⟨fun i ↦ Complex.log (values z i), log_partner hz⟩

theorem ray_logEntries {z : x.torus u} (hz : RightEntries z) : ray (logEntries hz) = z :=
  torus_ext fun i ↦ Complex.exp_log (values_ne z i)

def expLog (w : Fin n → ℤ) (z : Fin n → ℂ) : ℂ :=
  Complex.exp (∑ i, (w i : ℂ) / 2 * Complex.log (z i))

theorem expLog_one (w : Fin n → ℤ) : expLog w 1 = 1 := by simp [expLog]

theorem expLog_contDiff (w : Fin n → ℤ) : ContDiffAt ℂ ∞ (expLog w) 1 := by
  apply ContDiffAt.cexp
  apply ContDiffAt.sum
  intro i _
  exact contDiffAt_const.mul
    ((Complex.contDiffAt_log Complex.one_mem_slitPlane).comp (f := fun z : Fin n → ℂ ↦ z i) 1 (contDiffAt_apply ℂ (fun _ : Fin n ↦ ℂ) i 1))

theorem values_continuous (x : Marked n) (u : Bool) :
    Continuous (values (x := x) (u := u)) :=
  continuous_pi fun i ↦ x.valueChar_continuous u i

end BMSZ.Counting.Symmetric.Marked
