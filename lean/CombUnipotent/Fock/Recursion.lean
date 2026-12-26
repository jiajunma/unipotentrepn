import CombUnipotent.Fock.Tensor
import CombUnipotent.Fock.Example

/-! # Two precise tensor conventions for the unitary recursion on page 92 -/

noncomputable section

namespace BMSZ.UnitaryFock
open Module LinearMap Finset

open BMSZ.TypeA BMSZ.Orbit BMSZ.Theory

/-- The Boolean says whether to take the nontrivial double cover. -/
abbrev GroupLabel := Bool × Signs

/-- Representation classes include the zero class. The seed is the
trivial representation at (false,0,0) and the genuine character at
(true,0,0). Only descent pairs are used. The algebraic conditions on
the contragredient are separate from the definition of the lift. -/
structure System where
  G : GroupLabel → Type
  [group : ∀ g, Group (G g)]
  R : Type
  rep : (g : GroupLabel) → R → Action (G g)
  seed : Bool → R
  dual : GroupLabel → R → R
  ω : (g h : GroupLabel) → Action (G g × G h)
  lift : GroupLabel → GroupLabel → R → R

attribute [instance] System.group

namespace System
variable (M : System)

def run (contra : Bool) (t : PUP) : M.R :=
  if _h : t.shape.colLens = [] then M.seed t.cover
  else
    let x := run contra t.descend
    M.lift t.group t.descend.group (if contra then M.dual t.descend.group x else x)
termination_by t.shape.colLens.length
decreasing_by
  change t.shape.shiftLeft.colLens.length < _
  rw [shift_cols,List.length_tail]
  have := List.length_pos_iff.mpr _h
  omega

theorem run_step (contra : Bool) {t : PUP} (h : t.shape.colLens ≠ []) :
    M.run contra t = M.lift t.group t.descend.group
      (if contra then M.dual t.descend.group (M.run contra t.descend)
       else M.run contra t.descend) := by
  rw [run,dite_eq_right h]

theorem run_base (contra : Bool) {t : PUP} (h : t.shape.colLens = []) :
    M.run contra t = M.seed t.cover := by rw [run,dite_eq_left h]

def Full (g h : GroupLabel) (x : M.R) : Prop :=
  ∃ T : Action (M.G g × M.G h),
    Nonempty (Tensor (M.ω g h) (M.rep h x) T) ∧ T.Coinvariants (M.rep g (M.lift g h x))

def Printed : Prop := ∀ t : PUP, t.shape.colLens ≠ [] →
  M.Full t.group t.descend.group (M.run false t.descend)

def StandardFock : Prop :=
  Nonempty (Model (M.ω (false,(2,1)) (true,(1,1))) (M.ω (true,(1,1)) (false,(1,0))))

theorem printed_zero (hp : M.Printed) (hf : M.StandardFock) :
    Subsingleton (M.rep (false,(2,1)) (M.run false painting)).V := by
  have h₃ : painting.shape.colLens ≠ [] := by rw [show painting.shape.colLens = rows from columns]; decide
  have h₂ : painting.descend.shape.colLens ≠ [] := by
    rw [show painting.descend.shape.colLens = rows.tail from
      (shift_cols painting.shape).trans (congrArg List.tail columns)]
    decide
  have hu := hp painting h₃
  have hl := hp painting.descend h₂
  rw [groups.1,groups.2.1,M.run_step false h₂,groups.2.1,groups.2.2] at hu
  rw [groups.2.1,groups.2.2] at hl
  rw [M.run_step false h₃,groups.1,groups.2.1,M.run_step false h₂,groups.2.1,groups.2.2]
  obtain ⟨T,⟨U⟩,q⟩ := hu
  obtain ⟨R,⟨L⟩,r⟩ := hl
  exact hf.some.two_lifts_zero U L r q

theorem printed_fails (hp : M.Printed) (hf : M.StandardFock) :
    ¬ (M.rep painting.group (M.run false painting)).Simple := by
  rw [groups.1]
  have := M.printed_zero hp hf
  exact fun h ↦ (not_nontrivial _) h.1

end System

end BMSZ.UnitaryFock
