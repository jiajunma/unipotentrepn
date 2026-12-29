import CombUnipotent.Symmetric.MarkedHyperbolicBasis
import CombUnipotent.Symmetric.MarkedFrameIsometry

/-! # A signed frame exists precisely at the required signature -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Standard.UnitaryBlocks BMSZ.UnitaryFock.Covariant
open Hyperbolic

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {x : Marked n} {X : UnitaryData W} {B : Basis (Fin n) ℂ W}

theorem UnitaryFrame.signature (h : x.UnitaryFrame X B) :
    h.signed.profile.signature = X.form.indices ⊤ := by
  apply (UnitaryBlocks.coordinates (g := label h.signed.profile) X).mp
  exact (adapted h.signed).isometric h.signed_frame (marked h.signed)

theorem unitary_frame_iff (x : Marked n) (X : UnitaryData W) :
    (∃ (B : Basis (Fin n) ℂ W) (h : x.UnitaryFrame X B), h.signed = x) ↔
      x.profile.signature = X.form.indices ⊤ := by
  constructor
  · rintro ⟨B, h, he⟩
    simpa only [he] using h.signature
  · intro hs
    obtain ⟨e, he⟩ := (UnitaryBlocks.coordinates (g := label x.profile) X).mpr hs
    exact ⟨(basis x).map e, (adapted x).map (Y := X) he,
      ((adapted x).signed_map (Y := X) he).trans (marked x)⟩

theorem sheet_frame_iff (x : Marked n) (g : BMSZ.UnitaryFock.GroupLabel) :
    (∃ (B : Basis (Fin n) ℂ (Signature.V g)) (h : x.UnitaryFrame (signatureSpace g) B),
      h.signed = x) ↔ x.profile.signature = g.2 := by
  rw [unitary_frame_iff, signature_indices]

end BMSZ.Counting.Symmetric.Marked
