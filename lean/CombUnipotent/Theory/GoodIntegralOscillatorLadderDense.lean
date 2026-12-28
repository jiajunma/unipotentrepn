import CombUnipotent.Theory.GoodIntegralOscillatorLadderNumber

/-! # Density of the sum of finite oscillator grades -/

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

/-- The cutoff omits its top degree. -/
def cutoff (n : ℕ) : ℕ → Submodule ℂ (Model n)
  | 0 => ⊥
  | r+1 => grade n r ⊔ cutoff n r

theorem cutoff_step (n r : ℕ) : cutoff n r ≤ cutoff n (r+1) :=
  le_sup_right

theorem cutoff_mono (n : ℕ) : Monotone (cutoff n) :=
  monotone_nat_of_le_succ (cutoff_step n)

theorem grade_le {r k : ℕ} (h : r < k) : grade n r ≤ cutoff n k :=
  le_trans (show grade n r ≤ cutoff n (r+1) from le_sup_left) (cutoff_mono n h)

instance cutoff_finite (n r : ℕ) : FiniteDimensional ℂ (cutoff n r) := by
  induction r with
  | zero => rw [cutoff]; infer_instance
  | succ r ih => rw [cutoff]; infer_instance

def algebraic (n : ℕ) := ⨆ r, grade n r

theorem from_grade {r : ℕ} : grade n r ≤ algebraic n := le_iSup _ _

theorem from_cutoff {r : ℕ} : cutoff n r ≤ algebraic n := by
  induction r with
  | zero => exact bot_le
  | succ r ih => exact sup_le from_grade ih

theorem exists_cutoff {u : Model n} (hu : u ∈ algebraic n) :
    ∃ r, u ∈ cutoff n r := by
  have h : algebraic n ≤ ⨆ r, cutoff n r :=
    iSup_le fun r ↦ (grade_le (Nat.lt_succ_self r)).trans (le_iSup _ _)
  exact (Submodule.mem_iSup_of_directed _ (cutoff_mono n).directed_le).mp (h hu)

theorem down_algebraic {r : ℕ} {u : Model n} (hu : u ∈ grade n r) (v : Coord n) :
    down v u ∈ algebraic n := by
  cases r with
  | zero => rw [down_zero hu]; exact Submodule.zero_mem _
  | succ r => exact from_grade (down_mem hu _)

theorem momentum_stable (v : Coord n) (u : Model n) (hu : u ∈ algebraic n) :
    momentum v u ∈ algebraic n := by
  have hs : algebraic n ≤ (algebraic n).comap (momentum v).toLinearMap := by
    refine iSup_le fun r w hw ↦ ?_
    change momentum v w ∈ algebraic n
    have hc : (-2*I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    apply (Submodule.smul_mem_iff _ hc).mp
    rw [← up_down]
    exact Submodule.add_mem _ (from_grade (up_mem hw v)) (down_algebraic hw v)
  exact hs hu

theorem dense (n : ℕ) : Dense (algebraic n : Set (Model n)) :=
  Packets.dense (from_grade vacuum_mem) momentum_stable

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
