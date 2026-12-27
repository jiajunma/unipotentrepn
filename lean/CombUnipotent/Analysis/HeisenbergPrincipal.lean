import CombUnipotent.Analysis.HeisenbergChart
import CombUnipotent.Analysis.PrincipalModelSharp

/-! # The joint oscillator and the normalized minimal principal series -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Frame
open MeasureTheory Real Heisenberg

variable {G H J E U : Type*} [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace J] [CompactSpace J]
  [AddCommGroup E] [AddCommGroup U]
  [Module ℂ E] [Module ℂ U]
  [TopologicalSpace E] [TopologicalSpace U]
  [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  {B K : Subgroup H} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (D : Frame B K) (R : Roots D)
  (dk : Measure K) [IsProbabilityMeasure dk] [dk.IsMulRightInvariant]
  {dh : Measure H} {c : ℝ} (S : Cartan (n := 1) dh (source.jacobian c))
  {W : Oscillator (G × H) 24}

include R in
/-- All source coefficients are defined by the compact pairing. For a
smooth realization we need its two continuous restriction maps and the
fact that both contain the constant section. -/
theorem exact_exponent (hc₀ : 0 < c) (hS : Measurable S.coord)
    (hR : ∀ g, ∃ k l : K, g = k * D.a (S.coord g 0) * l)
    (hs : HC (2/2) 4 3 (fun r : Coord 1 ↦ D.sphericalFunction dk (D.a (r 0))))
    {Ξ : Coord 2 → ℝ} (hc : HC (2/2) 4 7 Ξ)
    (i : E →L[ℂ] C(K,ℂ)) (j : U →L[ℂ] C(K,ℂ))
    (hi : ∃ x, i x = 1) (hj : ∃ u, j u = 1)
    (T : G → Coord 2) (he : T 1 = 0) (ht : ∀ t : ℝ, 1 ≤ t → ∃ g, T g = wall t)
    (Z : Oscillator.CartanFrames J W 2 0 2 (T ∘ Prod.fst) (S.coord ∘ Prod.snd))
    (hW : W.Balanced) :
    ∃ (p : Seminorm ℂ (CompletedTensor E (BMSZ.Analysis.Model 24))) (q : Seminorm ℂ (CompletedTensor U (BMSZ.Analysis.Model 24))) (C : ℝ)
      (I : MatrixIntegral dh (D.coefficient dk i j) (fun h ↦ W.coeff (1,h)) p q C), 0 < C ∧
      IsGreatest {η : ℝ | Nonempty (ReducedBound I.form
        (fun g ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (W.move.left g)) T 2 η Ξ)}
        (-2) := by
  refine D.sharp (J := J) R dk S hc₀ hS hR hs hc i j hi hj T he ht W.move ?_ ?_
    (Vacuum.vector 24) (Vacuum.vector 24) hW.spherical Z.value
  · convert Z.chart using 1
  · exact fun y v ↦ ((W.coeff_continuous y v).comp
      (continuous_const.prodMk continuous_id)).measurable

end BMSZ.Analysis.Principal.Model.Frame
