import CombUnipotent.Theory.GoodIntegralOscillatorCWEliminate

/-! # Chain bounds and closed images for the original operators -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  (m : LiftMultiplicity R) (r : characters R ∈ D.characters R.G)
variable {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {t : R.G →* (X →L[ℂ] X)} {u : R.G →* (Y →L[ℂ] Y)}
  (ht : ModuleOf R t) (hu : ModuleOf R u) {l : ℕ}

include ht in
theorem irreducible_bound (s : Positive.Irreducible (fun g ↦ (t g).toLinearMap)) :
    AtMost t 1 := by
  have := ht.frechet.poly
  have := ht.frechet.t2
  let A := WavefrontRow.Incidence.Germs.action t
  rcases subsingleton_or_nontrivial X with hs|hn
  · have : Subsingleton A.V := hs
    exact fun n h ↦ (at_zero (A := A) n h).trans (by decide)
  exact one_step (A := A) ⟨hn,s⟩

include m r ht hu

theorem target (h : AtMost u l) : ClosedImages t u := by
  intro p he
  have := ht.frechet.poly
  have := ht.frechet.t2
  have := hu.frechet.poly
  have := hu.frechet.t2
  let A := WavefrontRow.Incidence.Germs.action t
  let B := WavefrontRow.Incidence.Germs.action u
  exact closed_of_target (.base A ht) (.base B hu) m p he r h

theorem source (h : AtMost t l) : ClosedImages t u := by
  intro p he
  have := ht.frechet.poly
  have := ht.frechet.t2
  have := hu.frechet.poly
  have := hu.frechet.t2
  let A := WavefrontRow.Incidence.Germs.action t
  let B := WavefrontRow.Incidence.Germs.action u
  exact length_closed m r (composition (.base A ht) m h) (.base B hu) p he

theorem images (h : AtMost u l) (p : X →L[ℂ] Y) (hp : ∀ g x, p (t g x) = u g (p x)) :
    SiegelLength.Images t p := by
  have := ht.frechet.poly
  have := ht.frechet.t2
  have := hu.frechet.poly
  have := hu.frechet.t2
  let A := WavefrontRow.Incidence.Germs.action t
  let B := WavefrontRow.Incidence.Germs.action u
  exact images_of_target (.base A ht) (.base B hu) m p hp r h

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
