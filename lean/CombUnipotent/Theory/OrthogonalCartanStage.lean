import CombUnipotent.Theory.OrthogonalCartanRefined
import CombUnipotent.Theory.FineVoganRegistration

/-! # Orthogonal stages and the inducing character on the given flag -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

open Analysis (Kind)
open Orbit Analysis.SectionTen.InductionStep
open FineMatrix.Native (restricted)
open FinePure (Setup Split)
open FineVogan (geometric fineType)

variable {T : Tower} {C : Charts T} {S : Stage} {xs : DualPart} {s : Kind}
    (v : Position C S (Langlands.BadGroup.kind s) (Langlands.BadGroup.sign xs s))
    (d : S.toClassicalGroup.CoverData) (hs : s = .B ∨ s = .C ∨ s = .D)

include v hs in
theorem kind : S.sig.kind = .B ∨ S.sig.kind = .D := by
  rw [v.kind]
  rcases hs with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  exact Or.inr rfl

include v hs in
theorem linear : S.sig.kind ≠ .M := by
  rcases kind v hs with h|h <;> simp [h]

def frame : FineMatrix.Frame S.space (nb xs s) :=
  FineMatrix.Native.orthogonal _ (kind v hs) (Setup.signature v).1 (Setup.signature v).2

def basis : Basis (frame v hs) (spare s) :=
  Basis.native _ (kind v hs) (Setup.signature v).1 (Setup.signature v).2

theorem frame_ordinary (A : CharacterSpace (Orthogonal.SpecialGroup S))
    (reg : ∀ X ∈ A.cw, FineExterior.Regular (restricted S.toClassicalGroup).compact.subtype X) :
    frame v hs = (Setup.ordinary v hs A reg).frame := rfl

def stageCharacter (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s) :
    Character (nb xs s) :=
  inducing d (linear v hs) (basis v hs) (FinePure.order xs s) h a

theorem painting (h : DualOrbit xs (root s)) (a b : Bad.PAP (badDiagram h) s) :
    RealConjugate d (linear v hs) (basis v hs) (stageCharacter v d hs h a)
      (stageCharacter v d hs h b) ↔ a = b :=
  orbit_iff d (linear v hs) (basis v hs) (FinePure.order xs s) h a hs b

end BMSZ.Theory.OrthogonalCartan
