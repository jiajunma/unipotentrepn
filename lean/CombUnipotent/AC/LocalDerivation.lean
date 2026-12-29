import Mathlib.RingTheory.Etale.Kaehler

/-! # Coordinate derivatives extend to a localization -/

noncomputable section

namespace BMSZ.AC.Submersion
open Algebra
open scoped Classical

variable {K R A B ι : Type} [Field K] [CommRing R] [CommRing A] [CommRing B]
  [Fintype ι]

variable [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
  [Algebra.FormallyEtale A B]

variable (B) in
def push (d : Derivation K A A) : Derivation K B B :=
  ((KaehlerDifferential.isBaseChange_of_formallyEtale K A B).lift
    ((Algebra.linearMap A B).comp d.liftKaehlerDifferential)).compDer
      (KaehlerDifferential.D K B)

theorem push_apply (d : Derivation K A A) (x : A) :
    push B d (algebraMap A B x) = algebraMap A B (d x) := by
  change (KaehlerDifferential.isBaseChange_of_formallyEtale K A B).lift
    ((Algebra.linearMap A B).comp d.liftKaehlerDifferential)
    (KaehlerDifferential.D K B (algebraMap A B x)) = _
  rw [← KaehlerDifferential.map_D K K A B,IsBaseChange.lift_eq,
    LinearMap.comp_apply,Derivation.liftKaehlerDifferential_comp_D]
  rfl

end BMSZ.AC.Submersion
