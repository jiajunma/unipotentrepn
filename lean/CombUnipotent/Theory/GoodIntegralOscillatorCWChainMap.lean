import CombUnipotent.Theory.GoodIntegralOscillatorCWRegistry
import CombUnipotent.Theory.SiegelTubeExact
import CombUnipotent.Theory.SiegelBarrierSharp

/-! # Closed embeddings carry strict invariant chains -/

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
open SiegelFrobenius Family.SiegelFactors
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open SiegelSeed Diagonal.Forms
namespace Sharp
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)

variable {X Y G : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {t : G → X →L[ℂ] X} {u : G → Y →L[ℂ] Y}
  (f : X →L[ℂ] Y) (hi : Function.Injective f)

include hi in
theorem closed_map (hx : CW.Frechet X) (hy : CW.Frechet Y)
    (hc : IsClosed (Set.range f)) : IsClosedMap f := by
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := hx
  let : UniformSpace f.range := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup f.range := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := hy.sub f.range hc
  have : BaireSpace f.range := frechet_baire _
  let p := f.rangeRestrict
  have hp : Function.Surjective p := fun ⟨_,x,rfl⟩ ↦ ⟨x,rfl⟩
  have hj : Function.Injective p := fun _ _ e ↦ hi (congrArg Subtype.val e)
  have hq := (open_of_surjective p hp).isQuotientMap p.continuous hp
  have h : IsClosedMap p := by
    intro S hS
    rw [← hq.isClosed_preimage,Set.preimage_image_eq _ hj]
    exact hS
  exact hc.isClosedEmbedding_subtypeVal.isClosedMap.comp h

omit [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y] in
include hi in
theorem chain_map (hc : IsClosedMap f) (e : ∀ g x, f (t g x) = u g (f x))
    {M : Submodule ℂ X} {n : ℕ} (h : Chain t ⊥ M n) :
    Chain u ⊥ (M.map f.toLinearMap) n := by
  have hI : SiegelLength.Images t f := fun S hs ↦ hc _ hs.1
  induction h with
  | start h =>
    have a := SiegelLength.image hI e h
    rw [Submodule.map_bot] at a ⊢
    exact .start a
  | step _ hlt hN ih =>
    refine ih.step ⟨Submodule.map_mono hlt.le,?_⟩ (SiegelLength.image hI e hN)
    intro h
    apply hlt.not_ge
    intro x hx
    obtain ⟨y,hy,he⟩ := h (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
    exact (hi he) ▸ hy

end Sharp
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
