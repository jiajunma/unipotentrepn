import CombUnipotent.Theory.GoodIntegralOscillatorCWLocalPair

/-! # Closed images on a specified invariant subspace -/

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

open WavefrontRow.Incidence.Germs.Column
namespace LocalImage

variable {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)] (r : characters R ∈ D.characters R.G)
variable {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {t : R.G →* (X →L[ℂ] X)} {u : R.G →* (Y →L[ℂ] Y)}
  (ht : ModuleOf R t) (hu : ModuleOf R u) {l k : ℕ}

include ht hu r

theorem restricted {N : Submodule ℂ X} (hn : Subrepresentation t N)
    (x : AtMost t k) (y : AtMost u l) (f : X →L[ℂ] Y)
    (e : ∀ g z, f (t g z) = u g (f z)) :
    IsClosed ((N.map f.toLinearMap) : Set Y) := by
  have := ht.frechet.poly
  have := ht.frechet.t2
  have := hu.frechet.poly
  have := hu.frechet.t2
  let A := WavefrontRow.Incidence.Germs.action t
  let B := WavefrontRow.Incidence.Germs.action u
  have a : Object R A := .base A ht
  have ep : (cut A N hn.2).Intertwines B (f.comp N.subtypeL) := fun g z ↦ e g z.val
  have hc := length_closed r (length (a.sub N hn.1 hn.2)
    (cut_bound hn.1 hn.2 x)) (.base B hu) y _ ep
  have he : (N.map f.toLinearMap : Set Y) = Set.range (f.comp N.subtypeL) :=
    Set.ext fun _ ↦ ⟨fun ⟨z,hz,he⟩ ↦ ⟨⟨z,hz⟩,he⟩,fun ⟨z,he⟩ ↦ ⟨z.val,z.prop,he⟩⟩
  rwa [he]

end LocalImage
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
