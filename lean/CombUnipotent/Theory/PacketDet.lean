import CombUnipotent.Theory.Presentation

/-! # The determinant on a smooth stage and the final twist of Theorem 3.16 -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace FinalTwist
open Analysis.Symplectic.Two.Fock
open Analysis.SectionTen
variable (S : Stage)

theorem square (g : S.G) : S.det g * S.det g = 1 :=
  full_square (S.native.defining.data.rep g)

theorem continuous_det : Continuous S.det := by
  have h (g : S.G) : S.det g = (S.matrix.matrix (S.native.cover.proj g)).det := by
    change LinearMap.det (S.matrix.rep (S.native.cover.proj g)).val.toLinearMap = _
    rw [← LinearMap.det_toMatrix S.space.polarBasis]
    rfl
  rw [show S.det = _ from funext h]
  exact (S.native.native.continuous.comp S.native.cover.cont).matrix_det

/-- The actual pullback of the determinant on the defining space. -/
def determinant : UnitaryCharacter S.G where
  val := Moment.determinant S.native.defining.data.rep
  cont := continuous_det S
  unit g := by
    change ‖S.det g‖ = 1
    have h := congrArg norm (square S g)
    rw [norm_mul,norm_one] at h
    nlinarith [norm_nonneg (S.det g)]

variable {S} (X : Smooth S)

/-- The Lie action is unchanged because the determinant is quadratic. -/
def twist : Smooth S where
  E := X.E
  π := (determinant S).twist X.π
  strong := (determinant S).strong X.π X.strong
  d := X.d
  compat := X.compat.twist (determinant S) (square S) S.add

def byBit (e : Fin 2) : Smooth S := if e = 1 then twist X else X

@[simp] theorem zero : byBit X 0 = X := ite_eq_right (by decide)
@[simp] theorem one : byBit X 1 = twist X := ite_eq_left rfl

/-- The special unipotent condition in §2.1 on an individual smooth
representation. The stage supplies the primitive ideal, independently
of the action to be tested. -/
structure Special (X : Smooth S) : Prop where
  nonzero : Nontrivial X.E
  simple : Analysis.Positive.Irreducible (fun g ↦ (X.π g).toLinearMap)
  genuine : Genuine S.native.defining X.π
  ideal : annihilator X.d = S.ideal

def Unitary (X : Smooth S) : Prop :=
  ∃ B : Analysis.Positive.Form X.E, UnitaryForm (fun g ↦ X.π g) B

variable {X}

theorem special_twist (h : Special X) : Special (twist X) := by
  refine ⟨h.nonzero,?_,?_,h.ideal⟩
  · intro M hc hm
    let m : Invariant ((determinant S).twist X.π) := ⟨M,hc,hm⟩
    exact h.simple M hc ((untwist (determinant S)) m).prop.2
  · intro hs g hg hn x
    change full (S.native.defining.data.rep g) • X.π g x = -x
    rw [hg,full_one,one_smul]
    exact h.genuine hs g hg hn x

theorem special (h : Special X) (e : Fin 2) : Special (byBit X e) := by
  unfold byBit
  split
  · exact special_twist h
  · exact h

theorem unitary (h : Unitary X) (e : Fin 2) : Unitary (byBit X e) := by
  unfold byBit
  split
  · obtain ⟨B,hB⟩ := h
    exact ⟨B,twist_unitary (determinant S) hB⟩
  · exact h

theorem cycle {v} (d : CharacterLaw S) (hv : S.cycles.has X.π v)
    (e : Fin 2) (he : e = 1 → OrthogonalSign S) :
    S.cycles.has (byBit X e).π (ACResult.linearPre e v) := by
  by_cases h : e = 1
  · subst e
    rw [one]
    exact d.det (he rfl) (determinant S) (fun _ ↦ rfl) hv
  · have he0 : e = 0 := by omega
    subst e
    rw [zero]
    exact hv

end FinalTwist

end BMSZ.Theory
