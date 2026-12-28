import CombUnipotent.Theory.SiegelBoundaryCharacter

/-! # Matching both signs at the real and metaplectic Siegel parabolics -/

noncomputable section

namespace BMSZ.Theory.SiegelBoundary
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed
open Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup}
  {D D' : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  {C : MatrixCoordinates A A₀} {C' : MatrixCoordinates U B₀} {C₀ : MatrixCoordinates R T}
  {s : Kind} {xs : DualPart} {q : Orbit.Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {i : Cases s xs}
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  (p : NativePlane C C' C₀ F i m₀ Z)

variable (j : Cases s xs)
def row : p.large →* ℂ where
  toFun t := SiegelSeed.phase (F.d j) (nativeFrame p) t.val
  map_one' := phase_one _ _ (F.phase j)
  map_mul' u v := phase_product (F.d j) (nativeFrame p) (keeps p u) (keeps p v)

include F j in
theorem real_kind (hd : s = .D) : R.sig.kind = .C := by
  have ha : A.sig.kind = .C := by rw [(F.d j).src,F.kind,hd]; rfl
  rcases (F.d j).signature.kinds with h|h
  · have := h.2.1
    simp [ActualExtension.orth,ha] at this
  exact h.1.trans ha

theorem ordinary (hs : s = .B ∨ s = .D) : p.Natural (row p j) := by
  refine ⟨(phase_continuous _ _).comp continuous_subtypeVal,?_,?_⟩
  · rcases hs with rfl|rfl
    · intro t
      exact phase_fourth _ (nativeFrame p) (F.phase j) (SiegelLift.metaplectic F j rfl) (keeps p t)
    intro t
    exact symplectic _ (nativeFrame p) (F.phase j) (real_kind (F := F) j rfl) (keeps p t)
  · intro hb t ht hn
    exact phase_deck _ (nativeFrame p) (F.phase j) (SiegelLift.metaplectic F j hb)
      ((F.kind j).trans hb) ht (fun h ↦ hn (Subtype.ext h))

end BMSZ.Theory.SiegelBoundary
