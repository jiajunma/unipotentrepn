import CombUnipotent.AC.HomCommutation
import CombUnipotent.AC.HomCompactMatrix
import CombUnipotent.AC.HomPainting

/-! # Central characters for the compact relations on the signature axes -/

noncomputable section

namespace BMSZ.AC.TypeA

open Matrix Module
open scoped Classical
open MvPolynomial Howe Howe.JointTest
open Analysis.SectionTen.Moment Fock
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open Theory.Paper.JAMS.PolarPath
open scoped ComplexConjugate
open Theory Theory.Paper.JAMS.Family Analysis.SectionTen.InductionStep BMSZ.TypeA

variable {X L : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup L] [Module ℂ L]
  {F : Layers L X}

namespace HomJoint
set_option maxHeartbeats 600000

open HomCompact

abbrev smallCompact (t : PUP) := compactPart t.descend.group

def compactSource (t : PUP) (χ : smallCompact t →* ℂ) :
    smallCompact t →* End ℂ (Pol (rectangle t)) :=
  HomCompact.source (polarity t) (polarity t.descend) (HomCompact.compactMatrix (axes t.descend)) χ

theorem source_commutes (t : PUP) (χ : smallCompact t →* ℂ)
    (u : smallCompact t) (i j : Fin t.shape.card) :
    Commute (leftMap (frame t) (letters_ccr (mixedFrame t)) (generator i j))
      (compactSource t χ u) :=
  commute_left (frame t) (polarity t) (polarity t.descend)
    (HomCompact.compactMatrix (axes t.descend)) χ u i j

/-- The Lie and compact maps change together in the ordinary tensor convention. -/
def homAction (t : PUP) (χ : smallCompact t →* ℂ)
    (d : Family.linear.U t.descend.shape.card →ₐ[ℂ] End ℂ (alg F))
    (k : smallCompact t → End ℂ (alg F)) :=
  action (frame t) (letters_ccr (mixedFrame t)) d (AlgHom.id ℂ _)
    (compactSource t χ) k (source_commutes t χ)

def ordinaryAction (t : PUP) (χ : smallCompact t →* ℂ)
    (d : Family.linear.U t.descend.shape.card →ₐ[ℂ] End ℂ (alg F))
    (k : smallCompact t → End ℂ (alg F)) :=
  action (frame t) (letters_ccr (mixedFrame t)) d (sourceChange (axes t.descend))
    ((compactSource t χ).comp (compactOpposite _)) k
    (fun u ↦ source_commutes t χ (compactOpposite _ u))

theorem compact_character (t : PUP) (ht : t.shape.colLens ≠ [])
    (χ : smallCompact t →* ℂ)
    (d : Family.linear.U t.descend.shape.card →ₐ[ℂ] End ℂ (alg F))
    (k : smallCompact t → End ℂ (alg F))
    (hd : Infinitesimal d (Center _).val (linearChar _ (linearValues t.descend.shape.colLens))) :
    let param := linearChar t.shape.card (linearValues t.shape.colLens)
    Infinitesimal (homAction t χ d k) (Center _).val param ∧
      Infinitesimal (ordinaryAction t χ d k) (Center _).val param := by
  refine ⟨(painting_character t ht d (compactSource t χ) k (source_commutes t χ) hd).1,?_⟩
  exact (painting_character t ht d ((compactSource t χ).comp (compactOpposite _)) k
    (fun u ↦ source_commutes t χ (compactOpposite _ u)) hd).2

end HomJoint

end BMSZ.AC.TypeA
