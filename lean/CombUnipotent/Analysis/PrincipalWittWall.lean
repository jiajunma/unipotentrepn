import CombUnipotent.Analysis.PrincipalWittRestricted
import CombUnipotent.Analysis.WallHCSharp

/-! # One wall suffices for sharpness -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three
open Real MeasureTheory Heisenberg

variable {H J : Type*} [Group H] [TopologicalSpace H] [TopologicalSpace J] [CompactSpace J]
  {Ξ : Coord 2 → ℝ} (hL : WallHC.Lower Ξ) (hU : WallHC.Upper Ξ)
  (T : H → Coord 2) (he : T 1 = 0) (ht : ∀ t : ℝ, 1 ≤ t → ∃ g, T g = wall t)
  {W : Oscillator (H × G) 24}
  (D : Oscillator.CartanFrames J W 2 0 2 (T ∘ Prod.fst) (cartan.coord ∘ Prod.snd))
  (hv : ∀ p : H × G, Vacuum.CartanValue 2 0 2 (T p.1) (cartan.coord p.2) 1 (W.vacuum p))

include hL hU he ht D hv in
theorem exact_wall {E U : Type*}
    [AddCommGroup E] [AddCommGroup U] [Module ℂ E] [Module ℂ U]
    [TopologicalSpace E] [TopologicalSpace U]
    (i : E →L[ℂ] C(K,ℂ)) (j : U →L[ℂ] C(K,ℂ))
    (hi : ∃ x, i x = 1) (hj : ∃ y, j y = 1) : ExponentAt T W Ξ i j := by
  obtain ⟨p,q,c,I,hc',hI⟩ :=
    exact_positive (WallHC.referenceHC 0) T he ht D hv i j hi hj
  refine ⟨p,q,c,I,hc',?_,?_⟩
  · obtain ⟨L⟩ := hI.1
    exact ⟨{ L with growth := WallHC.transfer hL L.growth }⟩
  · intro η hη
    by_contra! hgt
    obtain ⟨x,hx⟩ := hi
    obtain ⟨u,hu⟩ := hj
    refine hU.no_overconvergence (frame.projection dk) cartan I x u (Vacuum.vector 24)
      (Vacuum.vector 24) (frame.constant dk i j cartan_kak x u hx hu) scale_pos cartan_meas
      T W.move.left ?_ ⟨η,hgt,hη⟩
    intro t ht'
    obtain ⟨g,hg⟩ := ht t ht'
    refine ⟨g,hg,fun h ↦ ?_⟩
    rw [← W.move.first,← hg]
    exact hv (g,h)

namespace Split

theorem reference_sharp : continuousPicture.exponents coord osc (WallHC.reference 0) :=
  sharp (WallHC.referenceHC 0)

include hL hU

theorem restricted_wall (Z : Realization) : Z.exponents coord osc Ξ :=
  exact_wall hL hU coord rfl reaches frames value Z.i Z.i Z.admits Z.admits

theorem sharp_wall : continuousPicture.exponents coord osc Ξ :=
  restricted_wall hL hU continuousPicture

end Split
end BMSZ.Analysis.Principal.Model.Witt.Three
