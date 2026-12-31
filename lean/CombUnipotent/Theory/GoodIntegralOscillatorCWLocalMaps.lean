import CombUnipotent.Theory.GoodIntegralOscillatorCWLocalClosed

/-! # Bounding an embedded module and closing the image of a morphism -/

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

include ht hu

theorem bounded (m : Rank R u) (p : X →L[ℂ] Y) (ep : ∀ g x, p (t g x) = u g (p x))
    (hi : Function.Injective p) (h : AtMost u l) : AtMost t l := by
  have := hu.frechet.poly
  have := hu.frechet.t2
  intro n hn
  have hi' := Exact.injective_chain ht hu m p ep hi hn
  have htop : Subrepresentation u ⊤ :=
    ⟨by rw [Submodule.top_coe]; exact isClosed_univ,fun _ _ _ ↦ Submodule.mem_top⟩
  obtain ⟨d,hd,hle,_⟩ := SiegelLength.extend hi' htop le_top
  exact hle.trans (h d hd)

include r in
theorem closed (x : AtMost t k) (y : AtMost u l) : ClosedImages t u := by
  intro p hp
  have := ht.frechet.poly
  have := ht.frechet.t2
  have := hu.frechet.poly
  have := hu.frechet.t2
  let A := WavefrontRow.Incidence.Germs.action t
  let B := WavefrontRow.Incidence.Germs.action u
  exact length_closed r (length (.base A ht) x) (.base B hu) y p hp

end LocalImage
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
