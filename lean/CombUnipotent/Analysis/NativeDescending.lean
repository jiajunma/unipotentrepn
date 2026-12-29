import CombUnipotent.Analysis.NativeAscending
import CombUnipotent.Analysis.NativeClosure

/-!
# The descending condition for the full smooth lift

For arbitrary full lifts the descending condition is separate from
the two conditions for a pair of mutually separating quotients.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment

variable {V G I X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] [SeparatingDual ℂ X] {P : Paths V G I} {π : G → X →L[ℂ] X}

theorem Differential.ext_axes (D B : Differential P π) : D = B := by
  have he : D.atLine = B.atLine := by
    funext i
    apply LinearMap.ext
    intro x
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    exact fun L ↦ (D.deriv i x L).unique (B.deriv i x L)
  cases D
  cases B
  congr

end BMSZ.Analysis.SectionTen.Moment

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Theory Theory.InducedUnitary Theory.WavefrontRow.Incidence
open Symplectic BMSZ.Analysis.SectionTen.Moment

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

def ThetaDescending : Prop :=
  ∀ X : Theory.Action A.G, CasselmanWallach P.source (operators X) →
    ∀ D : Differential (S.native.paths P.target.finite) (full P.ω (operators X)),
      WellFounded ((· < ·) : HarishChandra.Parts (π := full P.ω (operators X))
        S.native.K.subtype D → _ → Prop)

theorem closure_iff_descending : P.HoweClosure ↔ P.ThetaDescending := by
  rw [P.closure_iff_length]
  constructor
  · intro h X a D
    obtain ⟨B, hb⟩ := h X a
    have := Fock.Analytic.separating_lift P.ω (operators X)
    rw [D.ext_axes B]
    exact hb.dcc
  intro h X a
  obtain ⟨D, hd, ha⟩ := (P.full_ascending a).ascending
  exact ⟨D, hd, ha, h X a D⟩

/-- The descending condition holds for every differential with these real axes. -/
theorem thetaDescending : P.ThetaDescending := P.closure_iff_descending.mp P.howeClosure

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
