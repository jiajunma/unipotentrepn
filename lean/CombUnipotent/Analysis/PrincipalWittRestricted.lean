import CombUnipotent.Analysis.PrincipalWittPositive

/-! # Sharpness from pointwise phase control on a restricted target -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three
open Real MeasureTheory Heisenberg

variable {H J : Type*} [Group H] [TopologicalSpace H] [TopologicalSpace J] [CompactSpace J]
  {Ξ : Coord 2 → ℝ} (hΞ : HC (2/2) 4 7 Ξ)
  (T : H → Coord 2) (he : T 1 = 0) (ht : ∀ t : ℝ, 1 ≤ t → ∃ g, T g = wall t)
  {W : Oscillator (H × G) 24}
  (D : Oscillator.CartanFrames J W 2 0 2 (T ∘ Prod.fst) (cartan.coord ∘ Prod.snd))
  (hv : ∀ p : H × G, Vacuum.CartanValue 2 0 2 (T p.1) (cartan.coord p.2) 1 (W.vacuum p))

include hΞ he ht D hv in
theorem exact_positive {E U : Type*}
    [AddCommGroup E] [AddCommGroup U] [Module ℂ E] [Module ℂ U]
    [TopologicalSpace E] [TopologicalSpace U]
    (i : E →L[ℂ] C(K,ℂ)) (j : U →L[ℂ] C(K,ℂ))
    (hi : ∃ x, i x = 1) (hj : ∃ y, j y = 1) : ExponentAt T W Ξ i j := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨u,hu⟩ := hj
  let P := frame.projection dk
  have hs : HC (2/2) 4 3 P.xi := by
    rw [show P.xi = fun r : Coord 1 ↦ frame.sphericalFunction dk (frame.a (r 0)) from
      funext (roots.xi dk)]
    exact hc
  let R : Controlled (frame.coefficient dk i j) (P.phi ∘ cartan.coord) :=
    ⟨_,_,Frame.supNorm_continuous i,Frame.supNorm_continuous j,
      fun h ↦ (exp_pos _).le.trans (P.lower _),
      P.compact_bound (frame.radial dk i j cartan_kak),
      fun a b ↦ (frame.coefficient_continuous dk i j a b).measurable⟩
  have h4 : (2:ℝ)^2 = 4 := by norm_num
  let Z : OscillatorChart J 24 W.coeff 2 8 6 (T ∘ Prod.fst) (cartan.coord ∘ Prod.snd) :=
    D.chart
  obtain ⟨p,q,c,I,hc',hI⟩ := OscillatorChart.first_lift (c := 2) (ν' := 3) (μ := -2)
    (ν := 7) (Ξ' := P.xi) (Ξ := Ξ) (by rw [h4]; exact P.input scale_pos hs)
    (by rw [h4]; exact hΞ) cartan (P.measurable_phi (frame.measurable dk))
    (by norm_num) R W.move Z he
    (fun y v ↦ ((W.coeff_continuous y v).comp (continuous_const.prodMk continuous_id)).measurable)
  refine ⟨p,q,c,I,hc',?_,?_⟩
  · rw [show (6:ℝ)-7-loss (2*2) (-2+8-3) = -2 by norm_num [loss]] at hI
    exact hI
  · intro η hη
    by_contra! hgt
    refine no_overconvergence P cartan I x u (Vacuum.vector 24) (Vacuum.vector 24)
      (frame.constant dk i j cartan_kak x u hx hu) scale_pos cartan_meas hΞ T W.move.left
      ?_ ⟨η,hgt,hη⟩
    intro t ht'
    obtain ⟨g,hg⟩ := ht t ht'
    refine ⟨g,hg,fun h ↦ ?_⟩
    rw [← W.move.first,← hg]
    exact hv (g,h)

namespace Split

theorem reaches (t : ℝ) (_ : 1 ≤ t) : ∃ a : A, coord a = wall t :=
  ⟨Multiplicative.ofAdd (wall t),rfl⟩

include hΞ

theorem restricted {E U : Type*}
    [AddCommGroup E] [AddCommGroup U] [Module ℂ E] [Module ℂ U]
    [TopologicalSpace E] [TopologicalSpace U]
    (i : E →L[ℂ] C(K,ℂ)) (j : U →L[ℂ] C(K,ℂ))
    (hi : ∃ x, i x = 1) (hj : ∃ y, j y = 1) : ExponentAt coord osc Ξ i j :=
  exact_positive hΞ coord rfl reaches frames value i j hi hj

theorem restricted_picture (Z : Realization) : Z.exponents coord osc Ξ :=
  restricted hΞ Z.i Z.i Z.admits Z.admits

theorem sharp : continuousPicture.exponents coord osc Ξ :=
  restricted_picture hΞ continuousPicture

end Split
end BMSZ.Analysis.Principal.Model.Witt.Three
