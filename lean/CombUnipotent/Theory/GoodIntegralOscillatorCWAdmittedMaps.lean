import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedClosed

/-! # Closed images locally and the first projection of a relation -/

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
namespace Ordinary

variable {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)] (r : characters R ∈ D.characters R.G)
variable {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {t : R.G →* (X →L[ℂ] X)} {u : R.G →* (Y →L[ℂ] Y)}
  (ht : ModuleOf R t) (hu : ModuleOf R u) {l k : ℕ}

include ht hu r

theorem restricted (m : Rank R u) {N : Submodule ℂ X} (hn : Subrepresentation t N)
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
  have hc := length_closed r (LocalImage.length (a.sub N hn.1 hn.2)
    (LocalImage.cut_bound hn.1 hn.2 x)) ⟨.base B hu,m⟩ y _ ep
  have he : (N.map f.toLinearMap : Set Y) = Set.range (f.comp N.subtypeL) :=
    Set.ext fun _ ↦ ⟨fun ⟨z,hz,he⟩ ↦ ⟨⟨z,hz⟩,he⟩,fun ⟨z,he⟩ ↦ ⟨z.val,z.prop,he⟩⟩
  rwa [he]

theorem closed (m : Rank R u) (x : AtMost t k) (y : AtMost u l) : ClosedImages t u := by
  intro f e
  have h := restricted r ht hu m
    (N := ⊤) ⟨by rw [Submodule.top_coe]; exact isClosed_univ,fun _ _ _ ↦ Submodule.mem_top⟩
    x y f e
  rw [Submodule.map_top] at h
  exact h

theorem left_closed (m : Rank R t) (x : AtMost t k) (y : AtMost u l) :
    Relation.LeftClosed t u := by
  intro N c s
  have hn : Subrepresentation (product t u) N := ⟨c,fun g z hz ↦ s g z.1 z.2 hz⟩
  exact restricted r (.pair ht hu) ht m hn (LocalImage.pair_bound ht hu m x y) x
    (ContinuousLinearMap.fst ℂ X Y) (fun _ _ ↦ rfl)

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
