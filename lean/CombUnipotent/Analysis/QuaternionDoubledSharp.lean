import CombUnipotent.Analysis.QuaternionDoubledFrames
import CombUnipotent.Analysis.QuaternionDoubledGeometry

/-! # Growth in the full enlarged group in Definition 7.2 -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

open BMSZ.Analysis.Positive.Rallis QuaternionicBoundary
open QuotientDual
abbrev Lift := CompletedTensor ℂ (Model 16)
abbrev Integral := MatrixIntegral QMat.ds trivialCoeff (fun g ↦ osc.coeff (1,g))
def target := osc.move.target osc.move_laws
abbrev outsideXi := QMat.orth.xi (QMat.dk .orthogonal)
abbrev outsideGeometry := QMat.geometry .orthogonal

theorem full {Ξ : Coord 2 → ℝ} (hΞ : HC (2/2) 4 5 Ξ) :
    ∃ (p q : Seminorm ℂ Lift) (c : ℝ) (I : Integral p q c), 0 < c ∧
      Sharp target I geometry 2 (-3) Ξ ∧
      ¬ ConvergentPair outsideGeometry geometry 2 4 outsideXi Ξ
        (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ)
          (target.onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨p,q,c,I,hc,h,hn⟩ :=
    QMat.reverse_full QMat.pairFrames QMat.pairSpherical hΞ QFour.coord QFour.coord_one
      embed coord_embed frames restriction
  have hs : Sharp target I geometry 2 (-3) Ξ := (sharp_iff target I geometry hΞ.pos).mpr h
  refine ⟨p,q,c,I,hc,hs,?_⟩
  rintro ⟨μ,η,hμ,h₁,h₂⟩
  obtain ⟨L,a,b,_,hL,_,_,hb⟩ := h₁.control QMat.orthHC.pos
  refine hn ⟨μ,-3,a 1 * b 1,L,hμ.trans_le (add_le_add le_rfl (hs.1.2 h₂)),
    mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _),hL,fun y ↦ ?_,h.1⟩
  simpa using! hb y 1 1


end BMSZ.Analysis.Principal.Model.Doubled
