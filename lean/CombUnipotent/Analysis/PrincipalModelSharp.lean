import CombUnipotent.Analysis.PrincipalModelDual
import CombUnipotent.Analysis.PrincipalConclusion

/-!
# The endpoint exponent from the compact induction data
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Frame
open MeasureTheory Real

variable {G H J E F U V : Type*} [Group G] [Group H]
  [TopologicalSpace J] [CompactSpace J]
  [AddCommGroup E] [AddCommGroup F] [AddCommGroup U] [AddCommGroup V]
  [Module ℂ E] [Module ℂ F] [Module ℂ U] [Module ℂ V]
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
  [Module ℝ F] [Module ℝ V] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [ContinuousSMul ℂ F] [ContinuousSMul ℂ V]
  [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  {B K : Subgroup H} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (D : Frame B K) (R : Roots D)
  (dk : Measure K) [IsProbabilityMeasure dk] [dk.IsMulRightInvariant]
  {dh : Measure H} {c : ℝ} (S : Cartan (n := 1) dh (source.jacobian c))
  {W : G × H → Pairing F V}

include R in
/-- All source coefficients are defined by the compact pairing. For a
smooth realization we need its two continuous restriction maps and the
fact that both contain the constant section. -/
theorem sharp (hc₀ : 0 < c) (hS : Measurable S.coord)
    (hR : ∀ g, ∃ k l : K, g = k * D.a (S.coord g 0) * l)
    (hs : HC (2/2) 4 3 (fun r : Coord 1 ↦ D.sphericalFunction dk (D.a (r 0))))
    {Ξ : Coord 2 → ℝ} (hc : HC (2/2) 4 7 Ξ)
    (i : E →L[ℂ] C(K,ℂ)) (j : U →L[ℂ] C(K,ℂ))
    (hi : ∃ x, i x = 1) (hj : ∃ u, j u = 1)
    (T : G → Coord 2) (he : T 1 = 0) (ht : ∀ t : ℝ, 1 ≤ t → ∃ g, T g = wall t)
    (M : Move W 1)
    (Z : OscillatorChart J 24 W 2 8 6 (T ∘ Prod.fst) (S.coord ∘ Prod.snd))
    (hw : ∀ y v, Measurable fun h ↦ W (1,h) y v)
    (y : F) (v : V)
    (hv : Vacuum.Spherical (fun a ↦ W a y v))
    (hW : ∀ a, ∃ ζ, ‖ζ‖ = 1 ∧ Vacuum.CartanValue 2 0 2
      (T a.1) (S.coord a.2) ζ (W a y v)) :
    ∃ (p : Seminorm ℂ (CompletedTensor E F)) (q : Seminorm ℂ (CompletedTensor U V)) (C : ℝ)
      (I : MatrixIntegral dh (D.coefficient dk i j) (fun h ↦ W (1,h)) p q C), 0 < C ∧
      IsGreatest {η : ℝ | Nonempty (ReducedBound I.form
        (fun g ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (M.left g)) T 2 η Ξ)}
        (-2) := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨u,hu⟩ := hj
  have hs' : HC (2/2) 4 3 (D.projection dk).xi := by
    rw [show (D.projection dk).xi =
        fun r : Coord 1 ↦ D.sphericalFunction dk (D.a (r 0)) from funext (R.xi dk)]
    exact hs
  exact Principal.sharp (D.projection dk) S hc₀ hS (D.measurable dk) hs' hc
    (supNorm_continuous i) (supNorm_continuous j) (D.radial dk i j hR)
    (fun a b ↦ (D.coefficient_continuous dk i j a b).measurable)
    T he ht M Z hw x u y v (D.constant dk i j hR x u hx hu) hv hW

end BMSZ.Analysis.Principal.Model.Frame
