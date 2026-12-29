import CombUnipotent.Analysis.NativeRallisDilationRegular
import CombUnipotent.Analysis.NativeRallisDilationScalar

/-! # Cayley coordinates on the compact subgroup of the doubled group -/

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

open Theory Theory.SiegelLength OpenCell.Compact.Diagonal.Forms
open scoped InnerProductSpace

variable {A U : ClassicalGroup}
  {D D' : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  {C : MatrixCoordinates A A₀} {C' : MatrixCoordinates U B₀} {C₀ : MatrixCoordinates R T}
  {s : Kind} {xs : DualPart} {q : Orbit.Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {i : Cases s xs}
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  (p : NativePlane C C' C₀ F i m₀ Z)

open Cayley

theorem compact_read :
    ∀ᶠ k : R.native.K in 𝓝 1,
      read (T k.val) ∈ p.forms.compactTangent p.space := by
  have ht := (C₀.cont.comp (continuous_subtypeVal (p := (· ∈ R.native.K)))).tendsto'
    1 1 (map_one T)
  filter_upwards [ht.eventually (near_read (R := (D × D') →L[ℝ] (D × D')))] with k hg
  have h := p.forms.ambient_preserves p.space p.form k.val
  exact ⟨group_back (p.forms.ambientForm p.space) p.forms.extra (T k.val) h hg.1,
    group_back (euclidean D D') p.forms.extra (T k.val)
      ⟨p.splitCoordinates.orthogonal k,h.2⟩ hg.1⟩

theorem units_near {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (V : Submodule ℝ (W →L[ℝ] W)) :
    ∀ᶠ x : V in 𝓝 0, IsUnit (1 - (2:ℝ)⁻¹ • x.val) ∧ IsUnit (chart x.val) := by
  have hc : Continuous (fun x : V ↦ 1-(2:ℝ)⁻¹ • x.val) := by fun_prop
  have hd : Continuous (fun x : V ↦ 1+(2:ℝ)⁻¹ • x.val) := by fun_prop
  filter_upwards [(Units.isOpen.preimage hc).mem_nhds (x := 0) (by simp),
      (Units.isOpen.preimage hd).mem_nhds (x := 0) (by simp)] with x hx hy
  change IsUnit (1 - (2:ℝ)⁻¹ • x.val) at hx
  change IsUnit (1 + (2:ℝ)⁻¹ • x.val) at hy
  exact ⟨hx,hy.mul hx.ringInverse⟩

set_option maxHeartbeats 440000 in
theorem compact_full :
    ∀ᶠ x : p.forms.compactTangent p.space in 𝓝 0,
      chart x.val ∈ Set.range (T.comp R.native.K.subtype) := by
  let V := p.forms.compactTangent p.space
  filter_upwards [units_near V] with x hu
  obtain ⟨hx,he⟩ := hu
  let P := p.forms
  let M := p.space
  have h := skew_forward (P.ambientForm M) P.extra ((2:ℝ)⁻¹ • x.val)
    ((P.tangent M).smul_mem _ x.prop.1) hx
  have h' := skew_forward (euclidean D D') P.extra ((2:ℝ)⁻¹ • x.val)
    ((lie (euclidean D D') P.extra).smul_mem _ x.prop.2) hx
  let e := LinearEquiv.ofBijective (chart x.val).toLinearMap
    (ContinuousLinearMap.isUnit_iff_bijective.mp he)
  have hs (v w : D × D') :
      P.d (e v).2 (e w).2 - P.u (e v).1 (e w).1 = P.d v.2 w.2 - P.u v.1 w.1 := by
    rw [← P.ambient_apply M p.form,← P.ambient_apply M p.form]
    exact h.1 _ _
  obtain ⟨g,hg⟩ := p.splitCoordinates.image.ambient e h.2 hs
  obtain ⟨k,hk⟩ := p.splitCoordinates.image.compact g (by
    intro x y
    rw [hg,hg]
    exact h'.1 x y)
  exact ⟨k,ContinuousLinearMap.ext fun x ↦ (hk x).trans (hg x)⟩

theorem regular_block {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (e : (X × X) ≃L[ℝ] (D × D'))
    (he : ∀ k : R.native.K, k.val ∈ p.large ↔ offBlock e (T k.val) = 0) :
    Regular (p.large.comap R.native.K.subtype) (fun k ↦ ‖offBlock e (T k.val⁻¹)‖) := by
  have hk : {k : R.native.K | T k.val = 1}.Finite :=
    (C₀.finite (F.phase i).large).preimage Subtype.val_injective.injOn
  exact Dilation.regular e (T := T.comp R.native.K.subtype) (p.forms.compactTangent p.space)
    (C₀.cont.comp continuous_subtypeVal) hk (compact_read p) (compact_full p) he
    (p.forms.compact_chart p.space p.form p.splitCoordinates.image C₀.cont
      continuous_subtypeVal hk p.splitCoordinates.orthogonal)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
