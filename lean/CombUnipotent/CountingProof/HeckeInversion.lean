import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneReverseRight

/-!
# Signed inversion of the canonical columns in Counting H11

Work over the integral Laurent ring before evaluating at one. The signed
pairing uses the right translate of the first index. Inversion of indices
recovers the left translate in the paper.
-/

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The length sign as an integral Laurent scalar. -/
def lengthSign (z : W) : Scalars := (-1) ^ cs.length z

/-- The signed pairing of H11 in inverse indices. -/
def signedPair [Fintype W] (b : W) (f g : Regular W) : Scalars :=
  ∑ z : W, lengthSign cs z * f (z * b) * g z

/-- Evaluation of the Laurent parameter at the unit of the integers. -/
def atOne : Scalars →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

/-- Entries of the canonical column at one, with row index last. -/
def atOneColumn (y x : W) : ℤ := atOne (canonical cs y x)

/-- The proposed dual column in formula (I), with row index last. -/
def dualColumn (b u x : W) : ℤ :=
  (-1 : ℤ) ^ (cs.length u + cs.length x) * atOneColumn cs (b * u) (b * x)

end BMSZ.Counting.Hecke
