import CombUnipotent.Theory.GoodIntegralOscillatorQuatExtract

/-! # Nonzero radial traces in the span of actual infinitesimal translates -/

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

variable {V : Submodule ℂ L.X} {x : L.X} {m : ℤ}
open SiegelBarrier (Stable first)

include hs hc hr hψ

theorem frequency (hV : Stable L V) (hx : Circle.mode B m x) (hv : x ∈ V) :
    ((r:ℂ) * (m + (r:ℂ))) • wave ((r:ℤ) * m + 1) ∈ traces B (first L V) ∧
    ((r:ℂ) * (r - (m:ℂ))) • wave ((r:ℤ) * m - 1) ∈ traces B (first L V) := by
  obtain ⟨d⟩ := Directional.native_multiplication u
  have hd := Circle.direction (u := u) hc
  obtain ⟨y,hy⟩ := Directional.induced_first B d hψ.continuous _ hd x
  have hy' : y ∈ first L V := Submodule.subset_span ⟨_,hv,_,hd.zero,hd.cont,hy⟩
  refine separate B hs hc _ (SmallD.stable_first hV) ⟨y,hy',fun a z ha hz ↦ ?_⟩
  exact (hy ((ContinuousMap.evalCLM ℂ a).comp B.compact)).unique
    (coefficient B hs hc hr hψ hx ha hz)

theorem first_hits (hp : 0 < r) (hV : Stable L V) (hx : Circle.mode B m x) (hv : x ∈ V) :
    (m ≠ -(r:ℤ) → wave ((r:ℤ) * m + 1) ∈ traces B (first L V)) ∧
    (m ≠ r → wave ((r:ℤ) * m - 1) ∈ traces B (first L V)) := by
  obtain ⟨hu,hd⟩ := frequency B hs hc hr hψ hV hx hv
  have hr' : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  constructor
  · intro he
    have h : (m:ℂ) ≠ -(r:ℂ) := by exact_mod_cast he
    have hn := mul_ne_zero hr' (mt eq_neg_of_add_eq_zero_left h)
    simpa only [inv_smul_smul₀ hn] using
      (traces B (first L V)).smul_mem ((r:ℂ) * (m + (r:ℂ)))⁻¹ hu
  intro he
  have h : (r:ℂ) ≠ (m:ℂ) := by exact_mod_cast he.symm
  have hn := mul_ne_zero hr' (sub_ne_zero.mpr h)
  simpa only [inv_smul_smul₀ hn] using
    (traces B (first L V)).smul_mem ((r:ℂ) * (r - (m:ℂ)))⁻¹ hd

end Quat
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
