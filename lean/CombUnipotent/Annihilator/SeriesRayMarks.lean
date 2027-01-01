import CombUnipotent.Annihilator.SeriesRayPlacement

/-! # The signed part of a labelled placement -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open scoped Classical

variable {ι β : Type} {n : ℕ}

/-- The assigned axes of the blocks selected by the inducing sign bit. -/
def rayMask [Fintype ι] (k : β → ℕ) (e : ι ≃ raySlots k) (σ : β → Bool) : Finset ι :=
  Finset.univ.filter fun i ↦ σ (e i).1 = true

/-- Selected positions, retaining each copy of a repeated block. -/
abbrev rayMarked (k : β → ℕ) (σ : β → Bool) :=
  {p : raySlots k // σ p.1 = true}

/-- The two parts index signed and unsigned blocks with independent multiplicities. -/
abbrev rayLabels (m l : Fin n → ℕ) :=
  (Σ j : Fin n, Fin (m j)) ⊕ (Σ j : Fin n, Fin (l j))

/-- The length minus one, on either part of the block label set. -/
def raySize (m l : Fin n → ℕ) : rayLabels m l → ℕ :=
  Sum.elim (fun z ↦ z.1.val) (fun z ↦ z.1.val)

/-- Exactly the first part of the labels contributes to the sign character. -/
def rayMark (m l : Fin n → ℕ) : rayLabels m l → Bool :=
  Sum.elim (fun _ ↦ true) (fun _ ↦ false)

/-- Identify a position in a signed string with its place in the full family. -/
def rayInclusion (m l : Fin n → ℕ) (u : signedSlots m) : raySlots (raySize m l) :=
  ⟨.inl ⟨u.1, u.2.1⟩, u.2.2⟩

/-- The sign monomial of an assignment reads exactly these original axes. -/
def raySupport [Fintype ι] (m l : Fin n → ℕ) (e : ι ≃ raySlots (raySize m l)) :
    Finset ι := rayMask (raySize m l) e (rayMark m l)

end BMSZ.Counting.Continuation.AV.Packet
