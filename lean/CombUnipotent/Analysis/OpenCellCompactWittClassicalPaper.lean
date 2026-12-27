import CombUnipotent.Analysis.OpenCellCompactWittClassicalPlaneOperators

/-! # The canonical real or quaternionic structure in the inducing character -/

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

def paper : p.datum.Paper p.X where
  e := p.E
  J := p.J
  s := sign U
  sign := cases_sign
  square := p.conj_square
  imag := ⟨(false,false),p.axis_I⟩
  conj := ⟨(true,false),p.axis_J⟩
  span := by
    rintro ⟨_|_,_|_⟩
    · exact ⟨0,1,0,0,by simp [p.axis_I]⟩
    · exact ⟨0,-1,0,0,by simp [p.inverse_I]⟩
    · exact ⟨0,0,1,0,by simp [p.axis_J]⟩
    · exact ⟨0,0,sign U,0,by simp [p.inverse_J]⟩

theorem quaternionic (h : s = .Cstar ∨ s = .Dstar) : p.paper.s = -1 := star_sign F k h

theorem small_ker : IsCompact (p.W.small.subtype.ker : Set p.W.small) := by
  rw [(MonoidHom.ker_eq_bot_iff _).mpr p.W.small.subtype_injective,Subgroup.coe_bot]
  exact isCompact_singleton

theorem locally_small : LocallyCompactSpace p.W.small := p.closed.locallyCompactSpace

theorem locally_large : LocallyCompactSpace p.large := p.closed_large.locallyCompactSpace

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
