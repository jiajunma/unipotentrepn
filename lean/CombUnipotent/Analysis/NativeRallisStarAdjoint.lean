import CombUnipotent.Analysis.NativeRallisStarIntegral
import CombUnipotent.Analysis.NativeRallisStarFunctional
import CombUnipotent.Analysis.NativeRallisStarHermitian

/-! # The adjoint of an embedding into a real scalar series -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

namespace ScalarAdjoint
variable {R : ClassicalGroup}
variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {Y Z : Sections R}
    (S : ScalarSection u ψ Y) (T : ScalarSection u (reciprocal ψ) Z)
variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {σ : R.G →* (X →L[ℂ] X)} {H : Positive.Form X}
    (h : UnitaryForm (fun g ↦ σ g) H)

variable [IsTopologicalAddGroup X]

include h in
set_option maxHeartbeats 320000 in
theorem transpose (ha : CW.ModuleOf R σ) (hm : CW.Rank R σ)
    (hg : Moderate (RadialGrowth.weight R.native.coord) σ)
    (hp : Concentrates S) (hc : Continuous ψ)
    (hr : ∀ t, conj (u.frame.native.char (reciprocal ψ) t) =
      u.frame.native.char (reciprocal ψ) t)
    (e : X →L[ℂ] Z.X) (he : ∀ g x, e (σ g x) = Z.τ g (e x)) :
    ∃ p : Y.X →L[ℂ] X,
      (∀ w y, H w (p y) = ∫ a, S.compact y a * conj (T.compact (e w) a) ∂R.dk) ∧
      ∀ g y, p (Y.τ g y) = σ g (p y) := by
  have : BaireSpace Y.X := frechet_baire _
  obtain ⟨hsep,hfirst,hpoly,hcomp⟩ := ha.frechet
  have ht : Accepts R.dk R.native.K.subtype σ {κ | Continuous κ} := by
    let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
    have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
    exact accepts_compact ha.compact
  let l := barMap (T.compact.comp e)
  obtain ⟨B,hb,hf⟩ := functional R.dk S.compact l
  have hu (g : R.G) (w : Bar X) (y : Y.X) :
      B w (Y.τ g y) = B (conjugateAction σ g⁻¹ w) y := by
    have h' := adjoint S T hc hr g y (e (ofBar w))
    rw [← he] at h'
    rw [hf,hf]
    exact h'
  obtain ⟨φ,hφ⟩ := compact_functionals R.dk l
  obtain ⟨p,hp,he⟩ := continuous_dual S (paired h) hb hu
    (smoothing h hm ht) (Relation.principal S hc) hp ha.frechet.complete
    (CW.Images.strong ha) hg φ (fun w y ↦ (hφ _ w).trans (hf w y).symm)
  exact ⟨p,fun w y ↦ (hp (toBar w) y).trans (hf _ y),he⟩

end ScalarAdjoint
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
