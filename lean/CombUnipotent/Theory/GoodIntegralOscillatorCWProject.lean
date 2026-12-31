import CombUnipotent.Theory.GoodIntegralOscillatorCWOperatorBound

/-! # Finite direct sums and the two projections of a closed invariant relation -/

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

variable {I : Type} [Fintype I]
  {E : I → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
  (v : ∀ i, R.G →* (E i →L[ℂ] E i)) (hv : ∀ i, ModuleOf R (v i))

include m r

include hv in
theorem sum_bound (d : I → ℕ) (h : ∀ i, AtMost (v i) (d i)) :
    AtMost (Globalization.sumAction v) (∑ i, d i) := by
  have hV : ModuleOf R (Globalization.sumAction v) := .indexed hv
  have hh (i) := (hv i).frechet.poly
  have hc (i) := (hv i).frechet.t2
  let A := WavefrontRow.Incidence.Germs.action (Globalization.sumAction v)
  let B (i) := WavefrontRow.Incidence.Germs.action (v i)
  let p (i) := ContinuousLinearMap.proj (φ := E) (R := ℂ) i
  have he (i) : A.Intertwines (B i) (p i) := fun _ _ ↦ rfl
  exact eliminate m r (.base A hV) (fun i ↦ .base (B i) (hv i)) p he
    Finset.univ d h (fun _ hx ↦ funext fun i ↦ hx i (Finset.mem_univ _))

include ht hu in
theorem projections {k : ℕ} (h : AtMost t l) (g : AtMost u k) :
    Relation.ClosedProjections t u := by
  intro N hc hi
  have hn : Subrepresentation (product t u) N := ⟨hc,fun a z hz ↦ hi a _ _ hz⟩
  have fst := images m r (.pair ht hu) ht h (ContinuousLinearMap.fst ℂ X Y)
    (fun _ _ ↦ rfl) N hn
  have snd := images m r (.pair ht hu) hu g (ContinuousLinearMap.snd ℂ X Y)
    (fun _ _ ↦ rfl) N hn
  exact ⟨fst,snd⟩

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
