import CombUnipotent.Howe.ScalarEvenMove
import CombUnipotent.Howe.ScalarEvenOff

/-! # The lifted elementary path on the actual cover -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

open BMSZ.Theory.GoodIntegral BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open scoped Matrix ComplexConjugate
open Module SiegelGenerator SiegelGraph SiegelSeed SiegelLength
open BMSZ.Analysis.Symplectic BMSZ.Analysis.Symplectic.Two
open BMSZ.Analysis.Polar.Lie
open scoped Matrix.Norms.Operator

set_option maxHeartbeats 2600000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {L : Sections R} {m : ℕ}
variable (E : SiegelWitt.Basis u (form m))

variable (Y : Matrix (Fin m) (Fin m) ℂ) (hr : (form m).sharp Y = Yᴴ)

def path : ℝ → R.G := GoodDirections.axis (F.phase k).large (element E Y hr)

theorem start : path E Y hr 0 = 1 :=
  (GoodDirections.direction (F.phase k).large (element E Y hr)).zero

/-- Differentiate a normalized block using the inverse action on its columns. -/
theorem tangent_block (a : R.native.K)
    {T U : R.V →ₗ[ℂ] (Fin m → ℂ)} {B : Matrix (Fin m) (Fin m) ℂ}
    (hb : ∀ v, T (off E Y v) = B *ᵥ U v) :
    Tangent (fun t ↦ move E T a (path E Y hr t)) (-B * move E U a 1) := by
  have hd (v : R.V) (j : Fin m) :
      HasDerivAt (fun t ↦ T ((rep R (path E Y hr t)⁻¹).val v) j) ((-B).mulVec (U v) j) 0 := by
    rw [Matrix.neg_mulVec,Pi.neg_apply,← hb v]
    exact SiegelBlock.inverse_entry (F.phase k).large (element E Y hr)
      ((LinearMap.proj j).comp T) v
  have he : Tangent (fun t ↦ E.frame.block T (a.val * path E Y hr t))
      (-B * E.frame.block U a.val) := by
    intro r j
    simp only [E.frame.entry,mul_inv_rev,map_mul,Matrix.mul_apply]
    exact hd ((rep R a.val⁻¹).val (E.e (Pi.single j 1)).val) r
  have h := he.right (E.frame.block E.frame.bottom a.val)⁻¹
  rw [mul_assoc] at h
  simpa only [move,mul_one] using h

theorem tangent_lower (a : R.native.K) :
    Tangent (fun t ↦ move E E.frame.bottom a (path E Y hr t))
      (-((form m).sharp Y * E.Z a)) := by
  have h := tangent_block E Y hr a (bottom E Y)
  rw [upper,neg_mul] at h
  exact h

theorem tangent_quotient (a : R.native.K) :
    Tangent (fun t ↦ move E E.frame.top a (path E Y hr t) *
      (move E E.frame.bottom a (path E Y hr t))⁻¹)
      (E.Z a * ((form m).sharp Y * E.Z a - (form m).sharp (E.Z a) * Y)) := by
  have top' := tangent_block E Y hr a (top E Y)
  rw [lower,mul_one] at top'
  exact SiegelGraph.quotient
    ((congrArg (· * E.Z a) (E.real a).compatible).trans (E.real a).unitary)
    (by rw [start,upper]) (by rw [start,lower]) top' (tangent_lower E Y hr a)

/-- The derivative exists in the section space and stays in the given
closed invariant subspace. The matrix formula will determine its values. -/
theorem path_derivative (S : ScalarSection u 1 L) {M : Submodule ℂ L.X}
    (hM : SiegelResidual.Subrepresentation L.τ M) {v : L.X} (hv : v ∈ M) :
    ∃ w ∈ M, ∀ a, HasDerivAt (fun t ↦ S.compact (L.τ (path E Y hr t) v) a)
      (S.compact w a) 0 := by
  obtain ⟨D⟩ := Directional.native_multiplication u
  have hp := GoodDirections.direction (F.phase k).large (element E Y hr)
  obtain ⟨w,hw⟩ := Directional.induced_first S D continuous_const _ hp v
  refine ⟨w,SiegelBarrier.first_le hM (le_refl M) ?_,
    fun a ↦ hw ((ContinuousMap.evalCLM ℂ a).comp S.compact)⟩
  exact Submodule.subset_span ⟨v,hv,path E Y hr,hp.zero,hp.cont,hw⟩

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
