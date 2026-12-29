import CombUnipotent.Symmetric.MarkedIrrepCoordinates
import CombUnipotent.Symmetric.MarkedCoverSubgroup
import CombUnipotent.Symmetric.MarkedLinearFrame

/-! # Algebraic irreducible classes on the actual type A line centralizers -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature _root_.BMSZ.Counting.Symmetric.Marked.Frame

variable {n : ℕ} {x : Marked n} {W : Type} [AddCommGroup W] [Module ℂ W]
  {B : Basis (Fin n) ℂ W} {g : GroupLabel} {s : Signs}

def LinearFrame.linearCharacters {q : Bool} {X : LinearData q W} (h : x.LinearFrame X B) :
    IrrepClasses (lineGroup B X.group.subtype) ≃ (x.torus false →* ℂ) :=
  FiniteIrrep.coordinates h.linearEquiv

def UnitaryFrame.unitaryCharacters {X : UnitaryData W} (h : x.UnitaryFrame X B) :
    IrrepClasses (lineGroup B X.group.subtype) ≃ (x.torus true →* ℂ) :=
  FiniteIrrep.coordinates h.unitaryEquiv

def UnitaryFrame.plainCharacters {C : Basis (Fin n) ℂ (V g)}
    (h : x.UnitaryFrame (signatureSpace g) C) (hg : g.1 = false) :
    IrrepClasses (Sheet.Lines C) ≃ (x.torus true →* ℂ) :=
  FiniteIrrep.coordinates (h.plainEquiv hg)

variable {C : Basis (Fin n) ℂ (V (true, s))}
  (h : x.UnitaryFrame (signatureSpace (true, s)) C)

def UnitaryFrame.coverCharacters : IrrepClasses (Sheet.Lines C) ≃ (x.detCover →* ℂ) :=
  FiniteIrrep.coordinates h.coverEquiv

theorem UnitaryFrame.character_deck (P : FiniteIrrep (Sheet.Lines C)) :
    h.coverCharacters P.classOf (Det.deck x) = -1 ↔ ∀ v, P.act (Sheet.flip C) v = -v := by
  have he : h.coverEquiv (Det.deck x) = Sheet.flip C := Subtype.ext h.cover_deck
  simpa only [UnitaryFrame.coverCharacters, he, neg_one_smul] using
    FiniteIrrep.coordinates_at h.coverEquiv P (Det.deck x) (-1)

theorem UnitaryFrame.character_phase (P : FiniteIrrep (Sheet.Lines C)) :
    h.coverCharacters P.classOf (Det.deck x) = -1 ↔
      ∀ k : Sheet.Lines C, Sheet.forget C k = 1 →
        ∀ v, P.act k v = scalar (true, s) k.val • v := by
  constructor
  · intro hp k hk v
    obtain ⟨z, rfl⟩ := h.coverEquiv.surjective k
    rw [h.cover_action] at hk
    have hz : Det.project x z = 1 :=
      h.unitaryEquiv.injective (hk.trans (map_one _).symm)
    rw [h.cover_phase, FiniteIrrep.coordinates_apply h.coverEquiv P]
    rcases (Det.kernel z).mp hz with rfl | rfl
    · rw [map_one, map_one]
    · exact congrArg (· • v) hp
  · intro hp
    apply (FiniteIrrep.coordinates_at _ _ _ _).mpr
    intro v
    rw [← show Det.phase x (Det.deck x) = -1 from rfl, ← h.cover_phase]
    apply hp
    rw [h.cover_action]
    exact map_one _

end BMSZ.Counting.Symmetric.Marked
