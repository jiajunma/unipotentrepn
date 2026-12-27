import CombUnipotent.Analysis.PrincipalWittParabolic
import CombUnipotent.Analysis.QuotientDualEndpoints

/-! # The minimal principal series on the actual compact picture -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three
open Real MeasureTheory Heisenberg
open BMSZ.Analysis.Principal.Model.Frame (sections one_mem)

theorem inducing (m : M) (b : B) :
    ∃ q : Quat, (m.val.val * b.val) u = first q ∧
      frame.weight b.val * ‖det q‖⁻¹ = exp (frame.u b) ∧
      frame.weight b.val * ‖det q‖ = exp (5 * frame.u b) :=
  levi.characters roots m b

theorem dual (g : G) (f h : C(K,ℂ)) :
    Frame.pair dk (frame.translate 1 g f) h = Frame.pair dk f (frame.translate 5 g⁻¹ h) :=
  roots.dual dk dg g f h

theorem jointly (d : ℝ) : Continuous (fun p : G × sections M ↦
    (⟨frame.translate d p.1 p.2,frame.translate_mem M levi p.2.property d p.1⟩ : sections M)) :=
  frame.joint_sections levi d

instance compact_right : dk.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have : IsProbabilityMeasure (dk.map (· * g)) :=
      ⟨by rw [Measure.map_apply (measurable_mul_const _) MeasurableSet.univ];simp⟩
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

abbrev incl : sections M →L[ℂ] C(K,ℂ) := (sections M).subtypeL

theorem has_const : ∃ x, incl x = 1 := ⟨⟨1,one_mem M⟩,rfl⟩

abbrev compactCoeff := frame.coefficient (E := sections M) (U := sections M) dk incl incl

universe uH uE uU uA
variable {H : Type uH} {J : Type*} [Group H] [TopologicalSpace H] [TopologicalSpace J] [CompactSpace J]
  {Ξ : Coord 2 → ℝ} (hΞ : HC (2/2) 4 7 Ξ)
  (T : H → Coord 2) (he : T 1 = 0) (ht : ∀ t : ℝ, 1 ≤ t → ∃ g, T g = wall t)
  {W : Oscillator (H × G) 24}
  (D : Oscillator.CartanFrames J W 2 0 2 (T ∘ Prod.fst) (cartan.coord ∘ Prod.snd))
  (hv : Vacuum.Spherical W.vacuum)

def ExponentAt (T : H → Coord 2) (W : Oscillator (H × G) 24) (Ξ : Coord 2 → ℝ)
    {E : Type uE} {U : Type uU}
    [AddCommGroup E] [AddCommGroup U] [Module ℂ E] [Module ℂ U]
    [TopologicalSpace E] [TopologicalSpace U]
    (i : E →L[ℂ] C(K,ℂ)) (j : U →L[ℂ] C(K,ℂ)) : Prop :=
    ∃ (p : Seminorm ℂ (CompletedTensor E (Model 24))) (q : Seminorm ℂ (CompletedTensor U (Model 24)))
      (c : ℝ) (I : MatrixIntegral dg (frame.coefficient dk i j) (fun g ↦ W.coeff (1,g)) p q c),
      0 < c ∧ IsGreatest {η : ℝ | Nonempty (ReducedBound I.form
        (fun h ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (W.move.left h)) T 2 η Ξ)} (-2)

def PaperAt (T : H → Coord 2) (W : Oscillator (H × G) 24) (Ξ : Coord 2 → ℝ)
    {α : Type uA} (d : RadialPolynomial.Geometry T α)
    {E : Type uE} {U : Type uU}
    [AddCommGroup E] [AddCommGroup U] [Module ℂ E] [Module ℂ U]
    [TopologicalSpace E] [TopologicalSpace U]
    (i : E →L[ℂ] C(K,ℂ)) (j : U →L[ℂ] C(K,ℂ)) : Prop :=
    ∃ (p : Seminorm ℂ (CompletedTensor E (Model 24))) (q : Seminorm ℂ (CompletedTensor U (Model 24)))
      (c : ℝ) (I : MatrixIntegral dg (frame.coefficient dk i j) (fun g ↦ W.coeff (1,g)) p q c),
      0 < c ∧
      QuotientDual.Sharp.{uH,0,uE,0,uU,0,uA,0} (W.move.target W.move_laws) I d 2 (-2) Ξ

include hΞ he ht D hv

theorem exact_exponent {E : Type uE} {U : Type uU}
    [AddCommGroup E] [AddCommGroup U] [Module ℂ E] [Module ℂ U]
    [TopologicalSpace E] [TopologicalSpace U]
    (i : E →L[ℂ] C(K,ℂ)) (j : U →L[ℂ] C(K,ℂ))
    (hi : ∃ x, i x = 1) (hj : ∃ y, j y = 1) : ExponentAt T W Ξ i j := by
  refine frame.sharp (J := J) roots dk cartan scale_pos cartan_meas cartan_kak hc hΞ
    i j hi hj T he ht W.move ?_ ?_ (Vacuum.vector 24) (Vacuum.vector 24) hv D.value
  · convert D.chart using 1
  · exact fun y v ↦ ((W.coeff_continuous y v).comp
      (continuous_const.prodMk continuous_id)).measurable


theorem exact_exponent_paper {E : Type uE} {U : Type uU}
    [AddCommGroup E] [AddCommGroup U] [Module ℂ E] [Module ℂ U]
    [TopologicalSpace E] [TopologicalSpace U]
    (i : E →L[ℂ] C(K,ℂ)) (j : U →L[ℂ] C(K,ℂ))
    (hi : ∃ x, i x = 1) (hj : ∃ y, j y = 1)  {α : Type uA} (d : RadialPolynomial.Geometry T α) :
    PaperAt T W Ξ d i j := by
  obtain ⟨p,q,c,I,hc',hI⟩ := exact_exponent hΞ T he ht D hv i j hi hj
  exact ⟨p,q,c,I,hc',(QuotientDual.sharp_iff _ I d hΞ.pos).mpr hI⟩

end BMSZ.Analysis.Principal.Model.Witt.Three
