import CombUnipotent.Theory.SiegelSeedPhase

/-! # Existence of a genuine inducing character at the specified parabolic -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

open Analysis.Symplectic.Two Diagonal.Forms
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
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  (p : NativePlane C C' C₀ F k m₀ Z)

theorem keeps (g : p.large) : Keeps p.X (rep R g.val) := (p.parabolic g.val).mp g.prop

def character (hb : s = .B) : p.large →* ℂ where
  toFun g := phase (F.d k) (native p hb) g.val
  map_one' := phase_one _ _ (F.phase k)
  map_mul' g h := phase_mul _ (native p hb) (F.phase k) (SiegelLift.metaplectic F k hb)
    (keeps p g) (keeps p h)

theorem natural (hb : s = .B) : p.Natural (character p hb) := by
  have hm := SiegelLift.metaplectic F k hb
  refine ⟨(phase_continuous _ _).comp continuous_subtypeVal,?_,?_⟩
  · subst s
    intro t
    exact phase_fourth _ (native p rfl) (F.phase k) hm (keeps p t)
  · intro _ t ht hn
    exact phase_deck _ (native p hb) (F.phase k) hm ((F.kind k).trans hb) ht
      (fun h ↦ hn (Subtype.ext h))

theorem seed (u : F.Coordinates k) : SiegelCharacter.Seed u :=
  fun hb ↦ ⟨character _ hb,natural _ hb⟩

end BMSZ.Theory.SiegelSeed
