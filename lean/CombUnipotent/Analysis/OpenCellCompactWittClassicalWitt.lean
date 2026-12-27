import CombUnipotent.Analysis.OpenCellCompactWittClassicalCoordinates

/-! # The two stabilizers and the radical for a native plane -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativePlane
variable {C C' C₀} (p : NativePlane C C' C₀ F k m₀ Z)
attribute [local instance] locally
open WittParabolic.Coordinates

include p in
theorem covering :
    Function.Injective B₀ ∨ (IsClosedMap B₀ ∧ IsPreconnected (Set.range A₀)) := by
  by_cases h : U.sig.kind = .M
  · have ht : A.sig.kind = .M := (F.d k).src.trans ((F.d k).tgt.symm.trans h)
    obtain ⟨hε,hd⟩ := Diagram.symplectic (Or.inr ht)
    exact Or.inr ⟨(p.W.proper C'.cont).isClosedMap,
      OpenCell.Compact.Symplectic.matrix_preconnected hd C.e A₀ hε
        A.native.defining.data.rep A.onto C.action⟩
  · exact Or.inl (C'.faithful (F.phase k).target h)

def par : Gram.Parabolic m₀ p.W.small.subtype U.native.K.subtype :=
  parabolic p.middleAction p.covering p.compactImage p.W.subtype

def Y : Gram.Witt p.par A₀ B₀ Z :=
  witt p.middleAction p.covering p.compactImage p.W.subtype

theorem radical : Diagonal.Forms.FaithfulRadical p.par B₀ :=
  faithful p.middleAction p.covering p.compactImage p.W.subtype

theorem closed : IsClosed (p.W.small : Set U.G) := p.W.closed_small C'.cont

theorem hflag (h) (hh : ∀ z, ∃ w, B₀ h (p.Y.l z) = p.Y.l w) : h ∈ p.par.P :=
  (show p.W.Stable h from hh)

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
