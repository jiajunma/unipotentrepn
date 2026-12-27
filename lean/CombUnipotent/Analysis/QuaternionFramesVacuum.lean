import CombUnipotent.Analysis.QuaternionFrames

/-! # The phase of the quaternionic plane-pair vacuum -/

noncomputable section
namespace BMSZ.Analysis.QuaternionFrames
open Heisenberg Principal.Model.QMat

theorem overlap (t r : Coord 1) :
    (∏ i, RankOne.overlap (weights (t 0) (r 0) i)) = Vacuum.coefficient 2 0 0 t r := by
  obtain ⟨a,b,⟨sa⟩,⟨sb⟩,⟨m⟩⟩ := matching t r
  refine Eq.trans ?_ (Vacuum.spectral_product m sa sb.dual)
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases le_total 0 (weights (t 0) (r 0) i) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,Vacuum.overlap_neg]

variable (W : Oscillator Pair 8)
    (hf : ∀ k, (W.atPoint (incl k)).op (Vacuum.vector 8) = Vacuum.vector 8)
    (hs : ∀ t r u, (W.atPoint (radial t r)).op u = scale (weights t r) u)

include hf hs

/-- The Gaussian integral is independent of the ordering of the two
parameters. No choice of phase for the partial Fourier transform enters. -/
theorem vacuum (g : Pair) :
    W.vacuum g = (Vacuum.coefficient 2 0 0 (spCoord.coord g.1) (orthCoord.coord g.2) : ℂ) := by
  obtain ⟨k,j,hg⟩ := decomposition g
  rw [Oscillator.vacuum_eq]
  conv_lhs => rw [hg,W.mul,W.mul,hf,hs]
  conv_lhs => rhs; rw [← hf k]
  rw [(W.atPoint (incl k)).iso,← overlap]
  simpa only [one_smul,one_mul] using!
    vacuum_coefficient (weights (sp.radial g.1) (orth.radial g.2)) 1

theorem positive (g : Pair) : 0 < (W.vacuum g).re := by
  rw [vacuum W hf hs,Complex.ofReal_re]
  exact Vacuum.coefficient_pos ..

theorem value (g : Pair) :
    Vacuum.CartanValue 2 0 0 (spCoord.coord g.1) (orthCoord.coord g.2) 1 (W.vacuum g) := by
  let H := Vacuum.realized 2 (spCoord.coord g.1) (orthCoord.coord g.2) 1
  rw [vacuum W hf hs,← one_mul (Vacuum.coefficient 2 0 0 (spCoord.coord g.1) (orthCoord.coord g.2) : ℂ),← H.eval]
  exact H

theorem kernel (g : Pair) :
    W.vacuum g = (RankOne.kernel (sp.radial g.1) (orth.radial g.2) ^ 4 : ℝ) := by
  simpa only [one_mul] using! (value W hf hs g).rank_one

end BMSZ.Analysis.QuaternionFrames
