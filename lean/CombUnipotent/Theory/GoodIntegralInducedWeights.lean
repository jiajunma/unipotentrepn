import CombUnipotent.Theory.InductionCenter
import CombUnipotent.Analysis.OpenCellCompactTenCharacter

/-! # Linear-factor weights of the natural Siegel character -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.OpenCell.Compact ClassicalGroup
open scoped Classical

namespace Induced
open Neutral InductionParameter

def shift : Kind → ℤ
  | .Cstar => 1
  | .Dstar => -1
  | _ => 0

def linear (s : Kind) (k : ℕ) := (spectrum k).map (· + shift s)

/-- The quaternionic shift in (7.21) uses complex dimension k. -/
theorem linear_point (s : Kind) (k : ℕ) :
    Center.point (linear s k) =
      (Center.point (spectrum k)).map (· + (Diagonal.Forms.parameter s : ℂ)) := by
  simp only [linear,Center.point,List.map_map]
  apply List.map_congr_left
  intro i _
  cases s <;> norm_num [Function.comp_def,shift,Diagonal.Forms.parameter] <;> ring

def block (s : Kind) : ℕ → DualPart
  | 0 => []
  | k+1 => if s = .Cstar ∨ s = .Dstar then (k+2) :: (if k = 0 then [] else [k])
           else [k+1,k+1]

theorem block_sum (s : Kind) (k : ℕ) : (block s k).sum = 2*k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [block]
    split
    · split <;> simp <;> omega
    · simp
      omega

theorem block_pos (s : Kind) (k : ℕ) : ∀ a ∈ block s k, 0 < a := by
  cases k with
  | zero => simp [block]
  | succ k =>
    simp only [block]
    split
    · split <;> simp
      omega
    · simp

end Induced
end BMSZ.Theory.GoodIntegral
