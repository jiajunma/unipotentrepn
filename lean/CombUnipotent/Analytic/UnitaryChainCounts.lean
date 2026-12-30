import CombUnipotent.CountingProof.AParity

/-! # Signed Jordan strings for the unitary parity calculation -/

namespace BMSZ.Counting.Analytic

open Orbit Finset

/-- The sign of the slot obtained by applying the odd operator k times
to the generator. The positive sign is true. -/
def slotColour (s : Bool) (k : ℕ) : Bool :=
  if k % 2 = 0 then s else !s

/-- Slots of colour t on one chain. -/
def colourSlots (d : ℕ) (s t : Bool) : Finset ℕ :=
  (range d).filter fun k ↦ slotColour s k = t

/-- Offsets where the target has the source colour and the image
of the generator is killed by the d-th power. -/
def chainOffsets (d l : ℕ) (s t : Bool) : Finset ℕ :=
  (Ico (l - d) l).filter fun k ↦ slotColour t k = s

/-- Incoming minus outgoing graded coefficients at the source chain. -/
def chainExcess (d l : ℕ) (s t : Bool) : ℤ :=
  ((chainOffsets l d t s).card : ℤ) - (chainOffsets d l s t).card

/-- Sign of the contribution from two generator labels. -/
def colourProduct (s t : Bool) : ℤ := if s = t then 1 else -1

/-- Each element of the index type is one chain, with multiplicities
retained even when lengths and generator signs agree. -/
def signedChainSum {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) (i : ι) : ℤ :=
  ∑ j, chainExcess (D i) (D j) (σ i) (σ j)

/-- The ambient determinant cover subtracts one copy of the length
from twice the candidate exponent. -/
def IntegralChainWeights {ι : Type} [Fintype ι] (cv : Bool) (D : ι → ℕ)
    (σ : ι → Bool) : Prop :=
  ∀ i, 2 ∣ signedChainSum D σ i - (cv.toNat : ℤ) * D i

/-- The two dimensions of an alternatingly graded family of chains. -/
def chainSignature {ι : Type} [Fintype ι] (D : ι → ℕ) (σ : ι → Bool) : Signs :=
  (∑ i, (colourSlots (D i) (σ i) true).card, ∑ i, (colourSlots (D i) (σ i) false).card)

/-- Only odd lengths can contribute to the difference of the two dimensions. -/
def oddChains {ι : Type} [Fintype ι] (D : ι → ℕ) : Finset ι :=
  univ.filter fun i ↦ D i % 2 = 1

/-- The heights of the columns of the orbit diagram in zero-based order. -/
def ChainColumns {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) : Prop :=
  ∀ j, xs.getD j 0 = (univ.filter fun i ↦ j < D i).card

/-- The parity of the first d columns compared with d good columns. -/
def ColumnParity (xs : DualPart) (p d : ℕ) : Prop :=
  (xs.take d).sum % 2 = (d * p) % 2

end BMSZ.Counting.Analytic
