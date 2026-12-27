import CombUnipotent.Analysis.PrincipalWittKAK
import CombUnipotent.Analysis.PrincipalEndpoint

/-!
# Proposition 7.4 in the hyperbolic matrix charts
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Plane
open MeasureTheory Real QuaternionicBoundary BMSZ.Analysis.Positive.Rallis

variable {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {B K : Subgroup G} {C L : Subgroup H} (A : Data B K 3) (D : Data C L 1)
    [MeasurableSpace B] [BorelSpace B] [LocallyCompactSpace B]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    [MeasurableSpace C] [BorelSpace C] [LocallyCompactSpace C]
    [MeasurableSpace L] [BorelSpace L] [CompactSpace L]
    (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]
    (dl : Measure L) [dl.IsHaarMeasure] [IsProbabilityMeasure dl]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [SFinite dg]
    (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant] [SFinite dh]

include dk dl in
theorem diverges {V : Type*} [NormedAddCommGroup V] (F : G × H → V)
    (hF : ∀ g y, ‖F (g,y)‖ = profile (A.radial g,D.radial y)) :
    ¬ Integrable F (dg.prod dh) :=
  haar_diverges (A.inner dk dg) (D.outer dl dh)
    (A.scale_pos dk dg) (D.scale_pos dl dh) (A.inner_meas dk dg) (D.outer_meas dl dh) F hF

theorem both_orders :
    (∀ t, Integrable (firstTerm (D.outer dl dh) t) dh) ∧
    (∀ y, Integrable (fun g ↦ oppositeTerm (A.inner dk dg) (D.outer dl dh) (g,y)) dg) ∧
    ¬ Integrable (outer (A.inner dk dg) (D.outer dl dh)) dg ∧
    ¬ Integrable (oppositeLift (A.inner dk dg) (D.outer dl dh)) dh :=
  ⟨first_integrable (D.outer dl dh) (D.scale_pos dl dh) (D.outer_meas dl dh),
    opposite_inner (A.inner dk dg) (D.outer dl dh) (A.scale_pos dk dg) (A.inner_meas dk dg),
    second_diverges (A.inner dk dg) (D.outer dl dh) (A.scale_pos dk dg)
      (D.scale_pos dl dh) (A.inner_meas dk dg) (D.outer_meas dl dh),
    opposite_diverges (A.inner dk dg) (D.outer dl dh) (A.scale_pos dk dg)
      (D.scale_pos dl dh) (A.inner_meas dk dg) (D.outer_meas dl dh)⟩

variable {J F V : Type*} [TopologicalSpace J] [CompactSpace J]
  [AddCommGroup F] [AddCommGroup V] [Module ℂ F] [Module ℂ V]
  [TopologicalSpace F] [TopologicalSpace V]
  [Module ℝ F] [Module ℝ V] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [ContinuousSMul ℂ F] [ContinuousSMul ℂ V]

theorem forward {W : G × H → Pairing F V} (M : Move W 1)
    (Z : OscillatorChart J 8 W 2 4 4
      ((A.inner dk dg).coord ∘ Prod.fst) ((D.outer dl dh).coord ∘ Prod.snd))
    (hm : ∀ y v, Measurable fun h ↦ W (1,h) y v)
    (y : F) (v : V) (hv : Vacuum.Spherical (fun a ↦ W a y v))
    (hW : ∀ a, ∃ ζ, ‖ζ‖ = 1 ∧ Vacuum.CartanValue 2 0 0
      ((A.inner dk dg).coord a.1) ((D.outer dl dh).coord a.2) ζ (W a y v)) :
    ∃ (p : Seminorm ℂ (CompletedTensor ℂ F)) (q : Seminorm ℂ (CompletedTensor ℂ V)) (c : ℝ)
      (I : MatrixIntegral dh trivialCoeff (fun h ↦ W (1,h)) p q c), 0 < c ∧
      IsGreatest {η : ℝ | Nonempty (ReducedBound I.form
        (fun g ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ ℂ) (M.left g))
          (A.inner dk dg).coord 2 η (A.xi dk))} (-1) :=
  forward_sharp (A.inner dk dg) (D.outer dl dh) (A.scale_pos dk dg) (D.scale_pos dl dh)
    (A.inner_meas dk dg) (D.outer_meas dl dh) (A.middleHC dk dg) (D.outsideHC dl dh)
    (funext fun _ ↦ A.radial_one) M Z hm y v hv hW

end BMSZ.Analysis.Principal.Model.Plane
