import CombUnipotent.Fock.CovariantTransfer
import CombUnipotent.Fock.CovariantInvolution
import CombUnipotent.Fock.CovariantRealization

/-! # When conjugating the second embedding keeps the printed recursion -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

open BMSZ.Theory BMSZ.TypeA

/-- Standard coordinates for the classical groups of the tower. -/
abbrev Coordinates (M : System) := ∀ g, M.G g ≃* Signature.group g

namespace Coordinates
variable {M : System} (S : Coordinates M)

def theta (g : GroupLabel) : M.G g ≃* M.G g :=
  ((S g).trans (Signature.involution g)).trans (S g).symm

theorem theta_involutive (g : GroupLabel) : Function.Involutive (S.theta g) := by
  intro x
  simp [theta,Signature.involution,Signature.opposite_twice]

theorem theta_deck (g : GroupLabel) (x : M.G g)
    (hx : Signature.projection g (S g x) = 1) : S.theta g x = x := by
  change (S g).symm (Signature.involution g (S g x)) = _
  rw [Signature.deck hx,MulEquiv.symm_apply_apply]

/-- The representation labels and seed are unchanged. The quotient
assigned to the new convention is verified by projective_step below. -/
abbrev alternate : System where
  G := M.G
  R := M.R
  rep := M.rep
  dual := M.dual
  seed := M.seed
  ω := fun g h ↦ reindex (S.theta h) (M.ω g h)
  lift := M.step

theorem same_run (t : PUP) : S.alternate.run false t = M.run true t := by
  by_cases h : t.shape.colLens = []
  · rw [System.run_base _ _ h,System.run_base _ _ h]
  · rw [System.run_step _ _ h,System.run_step _ _ h,same_run t.descend]
    rfl
termination_by t.shape.colLens.length
decreasing_by
  change t.shape.shiftLeft.colLens.length < _
  rw [shift_cols,List.length_tail]
  have := List.length_pos_iff.mpr h
  omega

/-- The MVW input is needed only for the smaller representations that
actually occur. No assertion about duality on arbitrary reducible
representations is made. -/
def MVW : Prop := ∀ t : PUP,
  let x := M.run true t
  Nonempty (Comparison (S.theta t.group) (M.rep t.group x) (M.rep t.group (M.dual t.group x)))

theorem projective_step (g h : GroupLabel) (x : M.R)
    (C : Comparison (S.theta h) (M.rep h x) (M.rep h (M.dual h x)))
    (hp : M.Projective g h (M.dual h x)) : S.alternate.Projective g h x := by
  obtain ⟨T,⟨U,hU⟩,hq⟩ := hp
  exact ⟨reindex (S.theta h) T,⟨C.tensor U,C.transfer U hU⟩,
    (reindex_coinvariants (S.theta h) T _).mpr hq⟩

theorem projective_run (hp : M.Completions) (h : S.MVW) (t : PUP)
    (ht : t.shape.colLens ≠ []) :
    S.alternate.Projective t.group t.descend.group (S.alternate.run false t.descend) := by
  rw [S.same_run]
  exact S.projective_step _ _ _ (h t.descend).some (hp t ht _)

theorem printed (hp : M.Completions) (h : S.MVW) : S.alternate.Printed :=
  fun t ht ↦ (S.projective_run hp h t ht).full

theorem equivalent (hp : M.Completions) (h : S.MVW) :
    S.alternate.Printed ∧ ∀ t, S.alternate.run false t = M.run true t :=
  ⟨S.printed hp h,S.same_run⟩

theorem three_box (hp : M.Completions) (h : S.MVW) (hj : JacobiModel M)
    (hd : M.Separates) (hs : M.StandardSum) :
    S.alternate.Printed ∧ Subsingleton (M.rep painting.group (M.run false painting)).V ∧
    Nontrivial (M.rep painting.group (S.alternate.run false painting)).V ∧
    S.alternate.run false painting ≠ M.run false painting := by
  rw [S.same_run]
  exact ⟨S.printed hp h,hj.test_both hp hd hs⟩

end Coordinates

end BMSZ.UnitaryFock.Covariant
