import CombUnipotent.AC.HomNullRotation
import CombUnipotent.AC.HomUnitaryAction
import CombUnipotent.AC.HomColumnPull
import CombUnipotent.Analysis.IntegralFockGeneration

/-! # The simultaneous scalar rotation on the signed null fibre -/

namespace BMSZ.AC.TypeA.HomNull
open BMSZ BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol BMSZ.AC.TypeA.HomCompact
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.Theory.Paper.JAMS.PolarPath
open Matrix Module
open scoped Classical ComplexConjugate
set_option maxHeartbeats 850000
open BMSZ.AC.TypeA.HomNull BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial

/-- The actual compact group rotates every null point by any prescribed unit scalar. -/
theorem compact_rotation {N n : ℕ} {g : GroupLabel} (s : Fin N → Bool)
    (e : Fin n ≃ Axis g) (z : Sites N n → ℂ)
    (hz : pointA s (positive g ∘ e) z * pointB s (positive g ∘ e) z = 0) (c : ℂ) (hc : conj c * c = 1) :
  ∃ k : compactPart g, Motion.substitute (cols s (positive g ∘ e) (HomCompact.compactMatrix e k)) z = c • z := by
  obtain ⟨P, ha, hp, ht, hb, hk⟩ := signed_projection s (positive g ∘ e) z hz
  obtain ⟨M, hm, hu, hA, hB⟩ := unitary_rotation s (positive g ∘ e) z ha hp ht hb hk c hc
  obtain ⟨k, hf, hi⟩ := realize_unitary e hm hu
  refine ⟨k, ?_⟩
  have hA' : pointA s (positive g ∘ e) z * direct (positive g ∘ e) (HomCompact.compactMatrix e k) =
      c • pointA s (positive g ∘ e) z := by
    rw [hf]
    exact hA
  have hB' : direct (positive g ∘ e) ((HomCompact.compactMatrix e k)⁻¹) * pointB s (positive g ∘ e) z =
      c • pointB s (positive g ∘ e) z := by
    rw [← map_inv (HomCompact.compactMatrix e) k, hi]
    exact hB
  funext x
  obtain ⟨i, a⟩ := x
  rw [column_pull s (positive g ∘ e) z (HomCompact.compactMatrix e k) i a]
  exact scalar_coordinates s (positive g ∘ e) z (HomCompact.compactMatrix e k) c hA' hB' i a

/-- Composition with a scalar rotation scales the input point of every polynomial. -/
theorem evaluation_scalar {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ} {z : ι → ℂ} {c : ℂ}
    (h : Motion.substitute M z = c • z) (p : Pol ι) :
  eval z (Motion.apply M p) = eval (c • z) p := by
  rw [Motion.evaluation M z p, h]

end BMSZ.AC.TypeA.HomNull
