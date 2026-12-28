import CombUnipotent.Theory.GoodIntegralOscillatorTubeLabel

/-! # The algebra of compact polynomial functions -/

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
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum

namespace GradeBasis
variable (e : GradeBasis R n)
open MvPolynomial
open Pf
variable (B : ScalarSection u ψ L) (hc : s = .Cstar) (hψ : u.frame.native.Natural ψ)

def algebra (u : F.Coordinates k) : Subalgebra ℂ (R.native.K → ℂ) where
  carrier := {f | ∃ p : Polynomials n, Alternating p ∧
    ∀ x, eval (e.point u false x) p = f x}
  mul_mem' := by
    rintro f g ⟨p,hp,hf⟩ ⟨q,hq,hg⟩
    exact ⟨p*q,skew_mul hp hq,fun x ↦ by rw [map_mul,hf,hg,Pi.mul_apply]⟩
  add_mem' := by
    rintro f g ⟨p,hp,hf⟩ ⟨q,hq,hg⟩
    exact ⟨p+q,(skewSpace n).add_mem hp hq,fun x ↦ by rw [map_add,hf,hg,Pi.add_apply]⟩
  algebraMap_mem' := fun c ↦ ⟨C c,by intro i j; simp,fun _ ↦ eval_C c⟩

variable (u)

theorem constant (c : ℂ) : (fun _ ↦ c) ∈ e.algebra u :=
  (e.algebra u).algebraMap_mem c

theorem entries_polynomial (i j : Point (Fin n)) :
    (fun x ↦ e.Z u x i j) ∈ e.algebra u := by
  refine ⟨entry i j,at_entry _ _,fun x ↦ ?_⟩
  exact Variation.at_entry i j (Z := fun k ↦ e.Z u x k.1 k.2) (e.skew u x)

variable {u}
include B hc hψ

theorem pfaffian_nonzero : eval (e.point u false 1) (principalPfaffian n n) ≠ 0 := by
  intro he
  apply e.nonzero B hc hψ false 0 (of_column (le_refl n))
  apply (e.vanishes B hc hψ false 0 _).mpr
  intro x
  rw [e.full_pfaffian,he,mul_zero]

theorem det_polynomial : (fun x ↦ Quat.det R x) ∈ e.algebra u := by
  let c := eval (e.point u false 1) (principalPfaffian n n)
  have hn : c ≠ 0 := e.pfaffian_nonzero (B := B) hc hψ
  refine ⟨c⁻¹ • principalPfaffian n n,
    (skewSpace n).smul_mem _ (of_column (le_refl n)).skew,fun x ↦ ?_⟩
  rw [smul_eq_C_mul,map_mul,eval_C,e.full_pfaffian,mul_comm _ (eval _ _),
    ← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  rfl

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
