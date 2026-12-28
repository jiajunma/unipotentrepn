import CombUnipotent.Theory.GoodIntegralOscillatorQuatFactor
import CombUnipotent.Theory.GoodIntegralOscillatorQuatDerivative
import CombUnipotent.Theory.GoodIntegralOscillatorQuatModes

/-! # Radial values and Lie derivatives of the actual normalized scalar sections -/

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


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace Quat

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} (B : ScalarSection u ψ L)
  (hs : Setup s xs q) (hc : s = .Cstar) {r : ℕ} (hr : xs.sum = 2 * r)
  (hψ : u.frame.native.Natural ψ)

open Rallis.Circle

variable {x : L.X} {m : ℤ} (hx : mode B m x)

include hs hc hr hψ hx

theorem at_rotation {a : R.native.K} {z : ℂ} (ha : Scalar R.space (rep R a.val) z)
    (hz : conj z * z = 1) (t : ℝ) :
    B.compact (L.τ (axis u hc t) x) a = radial z r m t := by
  obtain ⟨b,hb,he⟩ := Quat.compact (F := F) (k := k) hs hc (unit hz t)
  obtain ⟨p,hp,hd⟩ := Quat.factor hs hc hr hψ ha hz t hb
  rw [← B.translate]
  change B.compact (L.τ a.val (L.τ (axis u hc t) x)) 1 = _
  have hh : L.τ a.val (L.τ (axis u hc t) x) = L.τ (p.val * R.native.K.subtype b) x :=
    by rw [← show a.val * axis u hc t = p.val * R.native.K.subtype b from hp,map_mul]; rfl
  rw [hh,B.formula,hd,hx,he,hr,pow_mul (turn z t),square hz t,radial,zpow_mul,
    zpow_natCast,← conj_phase,
    mul_comm (phase z t) (conj _),Complex.conj_mul']
  simp only [div_eq_mul_inv,inv_pow,mul_comm]

theorem coefficient {a : R.native.K} {z : ℂ} (ha : Scalar R.space (rep R a.val) z)
    (hz : conj z * z = 1) :
    HasDerivAt (fun t ↦ B.compact (L.τ (axis u hc t) x) a)
      ((r:ℂ) * (m + (r:ℂ)) * (z ^ 2) ^ ((r:ℤ) * m + 1) +
        (r:ℂ) * (r - (m:ℂ)) * (z ^ 2) ^ ((r:ℤ) * m - 1)) 0 := by
  simp_rw [Quat.at_rotation B hs hc hr hψ hx ha hz]
  exact radial_diff z hz r m

end Quat
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
