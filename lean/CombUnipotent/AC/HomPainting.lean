import CombUnipotent.AC.HomLiftCharacter

/-! # The half-neutral character of each signed rectangular step of §12.2 -/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

open Module Howe Howe.JointTest Analysis.SectionTen.Moment Fock
open Theory Theory.Paper.JAMS.Family Analysis.SectionTen.InductionStep
open BMSZ.TypeA BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature

namespace HomJoint

def axes (t : PUP) : Fin t.shape.card ≃ Axis t.group :=
  (finCongr (show t.shape.card = t.group.2.1 + t.group.2.2 from t.dimension.symm)).trans
    finSumFinEquiv.symm

def polarity (t : PUP) (i : Fin t.shape.card) : Bool :=
  Sum.elim (fun _ ↦ true) (fun _ ↦ false) (axes t i)

abbrev rectangle (t : PUP) := Fin t.shape.card × Fin t.descend.shape.card

abbrev frame (t : PUP) := coordinatePair (rectangle t)

abbrev mixedFrame (t : PUP) :=
  polarize (frame t) (sameSign (polarity t) (polarity t.descend))

variable {X L K : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup L] [Module ℂ L]
  {F : Layers L X}

theorem painting_character (t : PUP) (ht : t.shape.colLens ≠ [])
    (d : Family.linear.U t.descend.shape.card →ₐ[ℂ] End ℂ (alg F))
    (r : K → End ℂ (Pol (rectangle t))) (k : K → End ℂ (alg F))
    (hr : ∀ u i j, Commute
      (leftMap (frame t) (letters_ccr (mixedFrame t)) (generator i j)) (r u))
    (hd : Infinitesimal d (Center _).val (linearChar _ (linearValues t.descend.shape.colLens))) :
    let h := letters_ccr (mixedFrame t)
    let χ := linearChar t.shape.card (linearValues t.shape.colLens)
    Infinitesimal (action (frame t) h d (AlgHom.id ℂ _) r k hr) (Center _).val χ ∧
    Infinitesimal (action (frame t) h d (sourceChange (axes t.descend)) r k hr) (Center _).val χ := by
  have hl (p : PUP) : (linearValues p.shape.colLens).length = p.shape.card :=
    (linearValues_length _).trans (YoungDiagram.sum_colLens_eq_card _)
  refine ⟨hom_lift _ _ _ _ _ hr (hl t.descend) (hl t) (pup_string t ht) hd,
    ordinary_lift _ _ _ _ _ hr (axes t.descend) (hl t.descend) (hl t) ?_ hd⟩
  rw [linearValues_multiset,linearValues_multiset,UnitaryLift.theta_parameter t ht]

end HomJoint
end BMSZ.AC.TypeA
