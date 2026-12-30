import CombUnipotent.Theory.TypeAPacketRegular
import CombUnipotent.Theory.TypeAPacketWall
import CombUnipotent.Theory.TypeAProof

/-! # From central characters and associated varieties to the actual classes -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open Counting Counting.JInduction Counting.Continuation Counting.Symmetric

namespace Frame
variable {G α : Type} [Group G] {n : ℕ} (F : Frame G n)
  (k : Deck G) (xs : DualPart) (bound : Action G → Prop)

/-- The geometric input on p. 5 at this parameter. On irreducible
classes with the stated central character, maximality is equivalent
to the complex associated variety being contained in the dual closure. -/
def Geometry : Prop :=
  ∀ (X : Action G) (q : F.Regular X), F.Irr k X → q.Central xs →
    (IsCoatom (Annihilator.ideal q.d) ↔ bound X)

/-- The point of the orbit filtration used in coherent continuation. -/
def AtPoint (X : Action G) : Prop :=
  F.Irr k X ∧ (∃ q : F.Regular X, q.Central xs) ∧ bound X

abbrev Point (P : α → Action G) := {x : α // F.AtPoint k xs bound (P x)}

variable {F k xs bound} {X : Action G}

theorem Geometry.identifies (h : F.Geometry k xs bound) (X : Action G) :
    F.AtPoint k xs bound X ↔ F.Special k xs X := by
  constructor
  · rintro ⟨hi,⟨q,hc⟩,hb⟩
    exact (q.special_iff k xs).mpr ⟨hi,hc,(h X q hi hc).mpr hb⟩
  · intro hx
    obtain ⟨q,_⟩ := hx.2
    obtain ⟨hi,hc,hm⟩ := (q.special_iff k xs).mp hx
    exact ⟨hi,⟨q,hc⟩,(h X q hi hc).mp hm⟩

def Geometry.classes (h : F.Geometry k xs bound) (P : α → Action G) :
    F.Point k xs bound P ≃ F.Packet k xs P :=
  Equiv.subtypeEquivRight fun _ ↦ h.identifies _

theorem Geometry.acts (h : F.Geometry k xs bound) (P : α → Action G)
    (x : F.Point k xs bound P) : P (h.classes P x).val = P x.val := rfl

end Frame

variable {xs : DualPart} {hs : xs.SortedGE} {p : ℕ}

/-- A second evaluation of the same coherent families, with the
irreducible basis indexed by actual representations at the point. -/
structure WallReading (M : A.Model hs p) (T : Type) where
  W : Type
  [add : AddCommGroup W]
  [mod : Module ℂ W]
  eval : Evaluation ((realize M.cut).comp (wall (target hs p))) (Σ c, M.I c) T W
  common : eval.basal = M.basis

attribute [instance] WallReading.add WallReading.mod

namespace WallReading
variable {T : Type} {M : A.Model hs p} (r : WallReading M T) (w : M.Witness)

def classes : M.U ≃ T := Wall.compare w.e r.eval (w.same.2.2.1.trans r.common.symm)

theorem lifts (u : M.U) : r.eval.lift (r.classes w u) = M.lift u := by
  rw [classes,Wall.lifts,w.same.2.2.2]

theorem coordinate (u : M.U) (v : M.cut.V) :
    r.eval.irr.repr (r.eval.ev v) (r.classes w u) = M.ev v u := by
  rw [classes,Wall.compare_coord,w.same.1,w.same.2.1,Pi.basisFun_repr]

variable {G α : Type} [Group G] {n : ℕ} {F : Frame G n} {k : Deck G}
  {bound : Action G → Prop} {P : α → Action G}

def packet (j : WallReading M (F.Point k xs bound P)) (h : F.Geometry k xs bound) :
    M.U ≃ F.Packet k xs P := (j.classes w).trans (h.classes P)

end WallReading

end BMSZ.Theory.TypeAPacket
