import CombUnipotent.Theory.SiegelComponentProjection

/-! # The two complementary projections and the compact interchange -/

noncomputable section

namespace BMSZ.Theory.SiegelComponent
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} (B : ScalarSection u ψ L)

variable (hc : Continuous (determinant R))

structure Interchange (R : ClassicalGroup) where
  k : R.native.K
  square : k * k = 1
  center : ∀ a, k * a = a * k
  neg : determinant R k = -1

variable (s₀ : Interchange R)

theorem apart (v : L.X) :
    projection B hc (L.τ s₀.k.val (projection B hc v)) = 0 := by
  apply B.inj
  ext1 a
  rw [projected,SiegelBarrier.shift,projected,map_zero]
  change _ = (0 : ℂ)
  rw [mask,mask,map_mul (determinant R),s₀.neg]
  rcases sq_eq_one_iff.mp (determinant_square R a) with he|he <;> rw [he] <;> ring

theorem resolve (v : L.X) :
    projection B hc v + L.τ s₀.k.val (projection B hc (L.τ s₀.k.val v)) = v := by
  apply B.inj
  ext1 a
  rw [map_add,add_apply,projected,SiegelBarrier.shift,projected,SiegelBarrier.shift,
    mul_assoc,s₀.square,mul_one,mask,mask,map_mul (determinant R),s₀.neg]
  ring

def components : Components L (determinant R) where
  proj := projection B hc
  swap := (L.τ s₀.k.val).toLinearMap
  left := equivariant B hc
  right := by
    intro a _ v
    change L.τ _ (L.τ _ v) = L.τ _ (L.τ _ v)
    apply B.inj
    ext1 b
    rw [SiegelBarrier.shift,SiegelBarrier.shift,SiegelBarrier.shift,SiegelBarrier.shift,
      mul_assoc,s₀.center,mul_assoc]
  disjoint := apart B hc s₀
  resolve := resolve B hc s₀
  inverse := Or.inr (by
    intro v
    change L.τ s₀.k.val (L.τ s₀.k.val v) = v
    apply B.inj
    ext1 a
    rw [SiegelBarrier.shift,SiegelBarrier.shift,mul_assoc,s₀.square,mul_one])

end BMSZ.Theory.SiegelComponent
