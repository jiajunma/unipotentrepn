import CombUnipotent.Analysis.NativeRallisSpectrumTangent

/-! # Extraction of the two noncompact polynomial steps -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

open Theory.SiegelBarrier (Simple Stable)
open Module
namespace ScalarSpectrum
variable {R : ClassicalGroup} {Y : Sections R}

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {j : Cases s xs} {u : F.Coordinates j}
  {ψ : u.frame.native.large →* ℂ} (S : ScalarSection u ψ Y)
  {Z : Sections R} (B : ScalarSection u (reciprocal ψ) Z)
  {n : ℕ} (D : Tube.Picture S n)

open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open Fischer.Motion Fischer.Variation
open Complex (I)

def step (r : Bool) (a : ℤ) (i : Fin n) (p : Tube.Polynomials n) :=
  if r then Casimir.direction a i p - edge i * p else Casimir.direction a i p

theorem extra_pair (z : ℂ) : extra true 1 z + -I * extra true I z = -2 * z := by
  apply Complex.ext <;> norm_num [extra,Complex.mul_re,Complex.mul_im]


open Tube.Picture (negative)
open MvPolynomial

theorem combine {i : Fin n} {x : R.native.K} (a : ℤ)
    (p : Tube.Polynomials n) (hp : Alternating p) (r : Bool) :
    let u := Quat.det R x ^ (-a - (n:ℤ))
    let f (c) := u * velocity a i (D.Z x) (negative i) c p +
      extra r c (D.Z x (Skew.diagonal i)) * S.compact (D.embed false a p) x
    f 1 + -I * f I = 2 * S.compact (D.embed false a (step r a i p)) x := by
  intro u f
  have hm := Variation.extract (negative i) i a (D.skew x) hp
  dsimp only [f]
  rw [mul_add,add_add_add_comm,mul_left_comm (-I) u,← mul_add,hm,← mul_assoc (-I),
    ← add_mul]
  cases r
  · simp only [extra,step,Bool.false_eq_true,ite_false,zero_mul,mul_zero,add_zero]
    rw [D.evaluate]
    exact mul_left_comm u (2:ℂ) (eval (half (D.Z x)) (Casimir.direction a i p))
  rw [extra_pair,D.evaluate,D.evaluate]
  change u * (2 * eval (half (D.Z x)) (Casimir.direction a i p)) +
    -2 * D.Z x (Skew.diagonal i) * (u * eval (half (D.Z x)) p) =
    2 * (u * eval (half (D.Z x)) (Casimir.direction a i p - edge i * p))
  rw [map_sub,map_mul,edge,Variation.at_entry _ _ (D.skew x),Skew.diagonal]
  ring

variable (hs : Setup s xs q) (hc : s = .Cstar) (hr : xs.sum = 2*n)
    (hψ : u.frame.native.Natural ψ)
    (e : Y.X ≃L[ℂ] Z.X) (he : ∀ x, B.compact (e x) = S.compact x)


include hs hc hr hψ he in
theorem ladder {i : Fin n} (g : D.Arc i 1) (g' : D.Arc i I) (a : ℤ)
    (p : Tube.Polynomials n) (hp : Alternating p) (r : Bool) :
    ∃ v w, Tangent e r g.path (D.embed false a p) v ∧
      Tangent e r g'.path (D.embed false a p) w ∧
      v + -I • w = (2:ℂ) • D.embed false a (step r a i p) := by
  obtain ⟨v,hv⟩ := tangent S B hψ e r g.direction (D.embed false a p)
  obtain ⟨w,hw⟩ := tangent S B hψ e r g'.direction (D.embed false a p)
  refine ⟨v,w,hv,hw,S.inj ?_⟩
  ext1 x
  rw [map_add,map_smul,map_smul,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  rw [correction S B D hs hc hr hψ e he g r hv (D.point (b := false) (c := 1) g a p x),
      correction S B D hs hc hr hψ e he g' r hw (D.point (b := false) (c := I) g' a p x)]
  exact combine S D (i := i) (x := x) a p hp r

include hs hc hr hψ he in
theorem transport (hg : D.Arcs) {r : Bool} {T : Y.X →L[ℂ] Y.X} (hT : Switch e r T)
    (i : Fin n) (a : ℤ) (p : Tube.Polynomials n) (hp : Alternating p)
    {z : ℂ} (hz : T (D.embed false a p) = z • D.embed false a p) :
    T (D.embed false a (step r a i p)) = z • D.embed false a (step (!r) a i p) := by
  obtain ⟨g⟩ := hg i 1
  obtain ⟨g'⟩ := hg i I
  obtain ⟨v,w,hv,hw,h₁⟩ := ladder S B D hs hc hr hψ e he g g' a p hp r
  obtain ⟨v',w',hv',hw',h₂⟩ := ladder S B D hs hc hr hψ e he g g' a p hp (!r)
  have h := congrArg T h₁
  rw [map_add,map_smul,map_smul,map_tangent S e hT hv hv' hz,
    map_tangent S e hT hw hw' hz,smul_comm (-I),← smul_add,h₂,smul_comm z] at h
  exact smul_right_injective _ (two_ne_zero : (2:ℂ) ≠ 0) h.symm
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
