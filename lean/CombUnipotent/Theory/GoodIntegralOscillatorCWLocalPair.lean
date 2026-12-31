import CombUnipotent.Theory.GoodIntegralOscillatorCWLocalUpper

/-! # A closed relation on two bounded modules with one admissible projection -/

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

theorem pair_bound (m : Rank R t) (x : AtMost t k) (y : AtMost u l) :
    AtMost (product t u) (k+l) := by
  have := ht.frechet.poly
  have := ht.frechet.t2
  let p := ContinuousLinearMap.fst ℂ X Y
  let i := ContinuousLinearMap.inr ℂ X Y
  have hk (z : X × Y) (hz : p z = 0) : ∃ v, i v = z :=
    ⟨z.2,Prod.ext hz.symm rfl⟩
  have hi : Function.Injective i := fun _ _ he ↦ congrArg Prod.snd he
  intro n hn
  obtain ⟨a,b,ha,hb,hle⟩ := Sharp.closure_split (v := u) (.pair ht hu) ht m p i
    (fun _ _ ↦ rfl) (fun g _ ↦ Prod.ext (map_zero (t g)).symm rfl) hk hi hn
  rw [Submodule.comap_top] at hb
  have htop : Subrepresentation t ⊤ :=
    ⟨by rw [Submodule.top_coe]; exact isClosed_univ,fun _ _ _ ↦ Submodule.mem_top⟩
  obtain ⟨d,hd,hd',_⟩ := SiegelLength.extend ha htop le_top
  exact hle.trans (Nat.add_le_add (hd'.trans (x d hd)) (y b hb))

include r in
theorem left_closed (m : Rank R t) (x : AtMost t k) (y : AtMost u l) :
    Relation.LeftClosed t u := by
  intro N c s
  have := ht.frechet.poly
  have := ht.frechet.t2
  have := hu.frechet.poly
  have := hu.frechet.t2
  let A := WavefrontRow.Incidence.Germs.action (product t u)
  let B := WavefrontRow.Incidence.Germs.action t
  have h : Stable A N := fun g z hz ↦ s g z.1 z.2 hz
  have a : Object R A := .base A (.pair ht hu)
  let p := (ContinuousLinearMap.fst ℂ X Y).comp N.subtypeL
  have ep : (cut A N h).Intertwines B p := fun _ _ ↦ rfl
  have hc := length_closed r (length (a.sub N c h)
    (cut_bound c h (pair_bound ht hu m x y))) (.base B ht) x p ep
  have he : Prod.fst '' (N : Set (X × Y)) = Set.range p :=
    Set.ext fun _ ↦ ⟨fun ⟨z,hz,he⟩ ↦ ⟨⟨z,hz⟩,he⟩,fun ⟨z,he⟩ ↦ ⟨z.val,z.prop,he⟩⟩
  rwa [he]

end LocalImage
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
