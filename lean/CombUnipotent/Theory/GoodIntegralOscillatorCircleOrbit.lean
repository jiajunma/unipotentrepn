import CombUnipotent.Theory.GoodIntegralOscillatorCircleDiff
import CombUnipotent.Theory.GoodIntegralOscillatorCircleDecomposition

/-! # Radial values of the determinant modes on the actual principal series -/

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

namespace Circle

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} (B : ScalarSection u ψ L)
  (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)
  (hψ : u.frame.native.Natural ψ)

def mode (B : ScalarSection u ψ L) (n : ℤ) (x : L.X) :=
  ∀ a : R.native.K, B.compact x a = SiegelRankOne.det R a ^ n

include hs hc hk hψ in
theorem exists_mode (n : ℤ) : ∃ x, mode B n x :=
  SiegelFourier.eigenfunction B hs hc hk hψ n

include hs hc hk hψ in
theorem at_rotation {x : L.X} {n : ℤ} (hx : mode B n x)
    {a : R.native.K} {z : ℂ} (ha : Scalar R.space (rep R a.val) z)
    (hz : conj z * z = 1) (t : ℝ) :
    B.compact (L.τ (axis u hc t) x) a = value z n t := by
  obtain ⟨b,hb,he⟩ := compact (F := F) (k := k) hs hc hk (unit hz t)
  obtain ⟨p,hp,hd⟩ := factor hs hc hk hψ ha hz t hb
  rw [← B.translate]
  change B.compact (L.τ a.val (L.τ (axis u hc t) x)) 1 = _
  have hh : L.τ a.val (L.τ (axis u hc t) x) = L.τ (p.val * R.native.K.subtype b) x :=
    by rw [← show a.val * axis u hc t = p.val * R.native.K.subtype b from hp,map_mul]; rfl
  rw [hh,B.formula,hd,hx,he,square hz t,value,← conj_phase,
    mul_comm (phase z t) (conj _),Complex.conj_mul']
  simp only [div_eq_mul_inv,inv_pow,mul_comm]

end Circle
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
