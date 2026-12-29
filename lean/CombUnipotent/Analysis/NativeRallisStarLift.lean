import CombUnipotent.Analysis.NativeRallisDilationDoubling

/-! # Representing transpose pairings by dilated compact-finite sections -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open OscillatorChoice.Rallis


variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
    {F : Family A U R s xs q} {k : Cases s xs}
    {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
    {Y : Sections R} (S : ScalarSection u ψ Y)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [T2Space X]
    [FirstCountableTopology X]
    {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    {ρ : R.G → W →L[ℂ] W} {σ : R.G → X →L[ℂ] X}
    {C : Pairing W X} {B : Pairing W Y.X}
    (c : QuotientDual.Paired ρ σ C)
    (hc : Continuous fun z : W × Y.X ↦ B z.1 z.2)
    (ha : ∀ g w x, B w (Y.τ g x) = B (ρ g⁻¹ w) x)
    (hs : Smoothing R.dk (Relation.tests R.native.K)
      (fun k w ↦ ρ (R.native.K.subtype k) w) C.flip)
    (ht : ∀ v, Continuous fun k ↦ Y.τ (R.native.K.subtype k) v)

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
  [T2Space X] [FirstCountableTopology X] in
include hc ha hs ht in
theorem finite_transpose (v : Y.X) (hv : FiniteOrbit R.native.K.subtype Y.τ v) :
    ∃ x, ∀ w, C w x = B w v := by
  obtain ⟨κ,hκ,hf,he⟩ := finite_reproduced R.dk R.native.K.subtype Y.τ v (ht v) hv
  let A : W →L[ℂ] ℂ := ⟨B.flip v,hc.comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨x,hx⟩ := hs κ ⟨hκ,hf⟩ A
  refine ⟨x,fun w ↦ ?_⟩
  let L : Y.X →L[ℂ] ℂ := ⟨B w,hc.comp (continuous_const.prodMk continuous_id)⟩
  change C.flip x w = L v
  rw [he,hx]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  change κ k * B (ρ (R.native.K.subtype k⁻¹) w) v = κ k * B w (Y.τ (R.native.K.subtype k) v)
  rw [map_inv,ha]

include c hc ha hs ht in
theorem continuous_dual [BaireSpace Y.X] (hp : Concentrates S)
    (hu : @CompleteSpace X (IsTopologicalAddGroup.rightUniformSpace _))
    (hv : ∀ x, Continuous fun g ↦ σ g x)
    (hm : Moderate (RadialGrowth.weight R.native.coord) σ)
    (j : C(R.native.K,ℂ) →L[ℂ] (W → ℂ)) (hj : ∀ w y, j (S.compact y) w = B w y) :
    ∃ p : Y.X →L[ℂ] X, (∀ w y, C w (p y) = B w y) ∧
      ∀ g y, p (Y.τ g y) = σ g (p y) := by
  refine Relation.continuous_map c hc ha hu (fun y ↦ ?_)
  let L : X →L[ℂ] (W → ℂ) := ContinuousLinearMap.pi fun w ↦
    ⟨C w,c.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have := Moment.separating (X := W → ℂ)
  have hf (v : Y.X) (hv : FiniteOrbit R.native.K.subtype Y.τ v) :
      ∃ x, ∀ g, L (σ g x) = j (S.compact (Y.τ g v)) := by
    obtain ⟨x,hx⟩ := finite_transpose hc ha hs ht v hv
    refine ⟨x,fun g ↦ funext fun w ↦ ?_⟩
    change C w (σ g x) = _
    rw [c.adjoint,hx,hj,ha]
  obtain ⟨x,hx⟩ := lift_scalar S hp hv hm hf y
  exact ⟨x,fun w ↦ (congrFun hx w).trans (hj w y)⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
