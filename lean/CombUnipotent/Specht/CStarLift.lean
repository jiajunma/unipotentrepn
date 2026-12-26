import CombUnipotent.Specht.OuterLift
import CombUnipotent.Specht.BadBranch

/-! # Actual induction through the bad even subgroup in type C* -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired Source DualPart DualPart.Weyl Pieri Orbit
variable {n : ℕ} (p : Nat.Partition n) (i : Branch)

abbrev pairedInduction (n : ℕ) :=
  ind (intoStar (Fin n)) (characterLine eta)

theorem C_factor {L V W : Type} [Group L] [Finite L]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (B : Representation ℂ L V) (D : Representation ℂ L W) :
    firstLift (even _).subtype (chosen p i) B (pairedInduction n) D =
      finrank ℂ (D.IntertwiningMap B) := by
  rw [first_product,lifted_induced,one_mul]

def C_test (S : Source) (P Q : YoungDiagram) :=
  if h : P.card + Q.card = S.rank then
    firstLift (even _).subtype (chosen p i) (label (S.chart h) (part P) (part Q))
      (pairedInduction n) (ind S.incl (characterLine S.χ))
  else 0

theorem C_test_eq (S : Source) (P Q : YoungDiagram) : C_test p i S P Q = S.mult P Q := by
  unfold C_test Source.mult
  split
  · rw [C_factor,ind_hom]
  · rfl

abbrev cDatum := inducing (.same true) .absent

abbrev CInduced (xs : DualPart) :=
  Σ w : Selected xs .C, Σ k : Sizes (.same true) .absent,
    Fin (C_test p i (cDatum k) (L xs .C w.val) (R xs .C w.val))

abbrev CStarTerms (xs : DualPart) (z : Signs) :=
  {x : CInduced p i xs // signStarC x.2.1 = z}

def cInducedEquiv (xs : DualPart) : CInduced p i xs ≃ Symplectic xs :=
  Equiv.sigmaCongrRight fun _ ↦ Equiv.sigmaCongrRight fun _ ↦ finCongr (C_test_eq p i _ _ _)

def cStarEquiv (xs : DualPart) (z : Signs) :
    CStarTerms p i xs z ≃ GoodTerms xs .Cstar z :=
  (cInducedEquiv p i xs).subtypeEquiv fun _ ↦ Iff.rfl

end BMSZ.Counting.Wreath
