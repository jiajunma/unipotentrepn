import CombUnipotent.Fock.Recursion
import CombUnipotent.Fock.Vacuum
import CombUnipotent.Fock.Cancellation

/-! # Full projective tensors and the three consecutive unitary lifts -/

noncomputable section

namespace BMSZ.UnitaryFock
open BMSZ.Theory LinearMap

open BMSZ.TypeA

def zeroGroup : GroupLabel := (true,(0,0))
def circle : GroupLabel := (false,(1,0))
def middle : GroupLabel := (true,(1,1))
def upper : GroupLabel := (false,(2,1))

theorem four_groups :
    painting.group = upper ∧ painting.descend.group = middle ∧
    painting.descend.descend.group = circle ∧
    painting.descend.descend.descend.group = zeroGroup := by
  have h : painting.shape.colLens = [1,1,1] := columns
  have hn (t : PUP) : t.descend.shape.colLens = t.shape.colLens.tail :=
    shift_cols t.shape
  have ht := example_tower
  rw [PUP.tower_step painting (by simp [h]),
      PUP.tower_step painting.descend (by simp [hn,h]),
      PUP.tower_step painting.descend.descend (by simp [hn,h]),
      PUP.tower_zero painting.descend.descend.descend (by simp [hn,h])] at ht
  simpa only [List.cons.injEq,and_true,zeroGroup,circle,middle,upper] using ht

namespace System
variable (M : System)

def Projective (g h : GroupLabel) (x : M.R) : Prop :=
  ∃ T : Action (M.G g × M.G h), (∃ U : Tensor (M.ω g h) (M.rep h x) T, U.Extends) ∧
    T.Coinvariants (M.rep g (M.lift g h x))

theorem Projective.full {M : System} {g h : GroupLabel} {x : M.R}
    (ht : M.Projective g h x) : M.Full g h x := by
  obtain ⟨T,⟨U,_⟩,hc⟩ := ht
  exact ⟨T,⟨U⟩,hc⟩

def step (g h : GroupLabel) (x : M.R) := M.lift g h (M.dual h x)
def first := M.step circle zeroGroup (M.seed true)
def second := M.step middle circle M.first
def third := M.step upper middle M.second

theorem run_three : M.run true painting = M.third := by
  have h : painting.shape.colLens = [1,1,1] := columns
  have hn (t : PUP) : t.descend.shape.colLens = t.shape.colLens.tail :=
    shift_cols t.shape
  obtain ⟨hu,hm,hc,hz⟩ := four_groups
  have he : painting.descend.descend.descend.cover = true := congrArg Prod.fst hz
  rw [M.run_step true (t := painting) (by simp [h]),
      M.run_step true (t := painting.descend) (by simp [hn,h]),
      M.run_step true (t := painting.descend.descend) (by simp [hn,h]),
      M.run_base true (t := painting.descend.descend.descend) (by simp [hn,h]),
      hu,hm,hc,hz,he]
  rfl

/-- The tensor and duality data are required only at the indicated pairs,
without requiring an oscillator at arbitrary incompatible covering groups. -/
structure ProjectiveSteps : Prop where
  first : M.Projective circle zeroGroup (M.dual zeroGroup (M.seed true))
  second : M.Projective middle circle (M.dual circle M.first)
  third : M.Projective upper middle (M.dual middle M.second)
  circleDual : Nonempty (DualPair (M.rep circle M.first) (M.rep circle (M.dual circle M.first)))
  middleDual : Nonempty (DualPair (M.rep middle M.second) (M.rep middle (M.dual middle M.second)))

end System

end BMSZ.UnitaryFock
