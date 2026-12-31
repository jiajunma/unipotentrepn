import CombUnipotent.Theory.TypeAPacketDuflo
import CombUnipotent.Theory.TypeAPacketDeck
import CombUnipotent.Theory.GoodUnitaryFairOccurs
import CombUnipotent.Theory.DufloMatrix

/-! # The type A packet on differentiated, genuine CW representatives -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open InducedUnitary

variable {G : Type} [Group G]

/-- A common system of paths for every class in a real form.
The Harish-Chandra parameter is recorded in doubled coordinates. -/
structure Frame (G : Type) [Group G] (n : ℕ) where
  R : Type
  [ring : Ring R]
  [alg : Algebra ℂ R]
  paths : Directions G R
  hc : Multiset ℤ → Character R
  /-- Complex matrix dimension, fixed before the central character. -/
  presentation : R ≃ₐ[ℂ] Paper.JAMS.Family.linear.U n
  cw : Set (Action G)

attribute [instance] Frame.ring Frame.alg

namespace Frame
variable {n : ℕ} (F : Frame G n)

/-- Pull back full central uniqueness from the defining matrix algebra. -/
theorem duflo : Duflo F.R :=
  matrix_duflo .linear n F.presentation

structure Regular (X : Action G) where
  d : F.R →ₐ[ℂ] Module.End ℂ X.V
  derived : Compatible F.paths (operators X) d
  separating : SeparatingDual ℂ X.V

def Differentiated : Prop := ∀ X ∈ F.cw, Nonempty (F.Regular X)

def character (xs : DualPart) : Character F.R := F.hc (UnitaryLift.parameter xs)

def ideal (xs : DualPart) : TwoSidedIdeal F.R := maximal F.duflo (F.character xs)

/-- Vanishing on the actual smooth space, with the derivative
calculated using the prescribed group paths. -/
def Killed (xs : DualPart) (X : Action G) : Prop :=
  ∃ q : F.Regular X, ∀ r ∈ F.ideal xs, ∀ v, q.d r v = 0

def Irr (k : Deck G) (X : Action G) : Prop := X ∈ F.cw ∧ k.Genuine X ∧ X.Simple

def Special (k : Deck G) (xs : DualPart) (X : Action G) : Prop :=
  F.Irr k X ∧ F.Killed xs X

abbrev Packet {α : Type} (k : Deck G) (xs : DualPart) (P : α → Action G) :=
  {x : α // F.Special k xs (P x)}

variable {F} {X Y : Action G}

namespace Regular
variable (q : F.Regular X)

theorem unique (p : F.Regular X) : q.d = p.d := by
  let := q.separating
  exact q.derived.unique p.derived

theorem intertwined (p : F.Regular Y) (f : X.V →L[ℂ] Y.V)
    (hi : X.Intertwines Y f) (a : F.R) (v : X.V) : f (q.d a v) = p.d a (f v) := by
  let := p.separating
  exact q.derived.intertwine p.derived f hi a v

theorem killed_iff (xs : DualPart) :
    F.Killed xs X ↔ ∀ r ∈ F.ideal xs, ∀ v, q.d r v = 0 := by
  refine ⟨?_,fun h ↦ ⟨q,h⟩⟩
  rintro ⟨p,h⟩
  rwa [q.unique p]

theorem equal_iff (xs : DualPart) (hn : Nontrivial X.V) :
    F.Killed xs X ↔ Annihilator.ideal q.d = F.ideal xs :=
  (q.killed_iff xs).trans (kernel_iff F.duflo _ q.d)

def Central (xs : DualPart) : Prop :=
  Infinitesimal q.d (Subalgebra.center ℂ F.R).val (F.character xs)

theorem special_iff (k : Deck G) (xs : DualPart) :
    F.Special k xs X ↔
      F.Irr k X ∧ q.Central xs ∧ IsCoatom (Annihilator.ideal q.d) := by
  exact and_congr_right fun hx ↦ (q.equal_iff xs hx.2.2.1).trans (annihilator_iff F.duflo _ q.d)

end Regular

end Frame

end BMSZ.Theory.TypeAPacket
