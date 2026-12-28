import CombUnipotent.Theory.GoodIntegralOscillatorTubeRotation

/-! # No closedness is needed for compact row stability -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open Fischer.Motion
namespace Picture
variable (D : Picture B n)

theorem pullback (b : Bool) (a : ℤ) (p : Polynomials n) (k : R.native.K)
    (M : Point (Fin n) → Point (Fin n) → ℂ)
    (hz : ∀ x j, star b (D.Z (x*k) j) =
      substitute (tensor M) (fun i ↦ star b (D.Z x i)) j) :
    L.τ (R.native.K.subtype k) (D.embed b a p) = star b (Quat.det R k) ^ (-a - (n:ℤ)) •
      D.embed b a (Motion.apply (tensor M) p) := by
  apply B.inj
  apply ContinuousMap.ext
  intro x
  have he : star b (Quat.det R (x*k)) = star b (Quat.det R x) * star b (Quat.det R k) := by
    cases b <;> simp [star]
  rw [SiegelFourier.translate,D.evaluate,map_smul,smul_apply,smul_eq_mul,D.evaluate,
    evaluation,he,mul_zpow]
  rw [funext (halves (tensor M) (fun i ↦ star b (D.Z x i)))]
  simp only [hz]
  ring

theorem stable_rows (h : D.Rotations false) : D.Rows := by
  intro b a V hv
  apply Motion.rows
  intro H hh
  obtain ⟨A,h₀,hd,hk⟩ := D.orient h b H hh
  refine ⟨A,h₀,hd,fun t p hp ↦ ?_⟩
  obtain ⟨k,hk⟩ := hk t
  have he := hv k _ (show D.embed b a p ∈ V from hp)
  change L.τ (R.native.K.subtype k) (D.embed b a p) ∈ V at he
  rw [D.pullback b a p k (A t) hk] at he
  have hn : star b (Quat.det R k) ≠ 0 := by
    have hn : Quat.det R k ≠ 0 := by
      intro he
      simpa [he] using Quat.unitary k
    cases b <;> simp [star,hn]
  exact (V.smul_mem_iff (zpow_ne_zero _ hn)).mp he

end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
