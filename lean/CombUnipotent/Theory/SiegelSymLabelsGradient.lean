import CombUnipotent.Theory.SiegelSymLabelsData

/-! # The kernel of polynomial restriction is stable by partial derivatives -/

noncomputable section

namespace BMSZ.Theory.SiegelSymSpectrum
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open Fischer SiegelSymmetric SiegelCongruence SiegelSymCasimir
open Skew.Compact (Adjacent liftWeight)
open ClassicalGroup.Family.SiegelFactors
open Tube (star)
open Fischer.Motion
open scoped Matrix
open Tube (generated contains generated_le stable_generated finite_generated)
open Skew (Entries row)
open MvPolynomial
open SiegelJacobi (entry minor minor_ne)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

variable (H : D.Data)
include H

theorem unitary (b : Bool) (k : R.native.K) :
    D.orientation b k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  cases b
  · exact H.unitary k
  rw [orientation_true,Matrix.mem_unitaryGroup_iff]
  change (D.coords k)ᴴ * ((D.coords k)ᴴ)ᴴ = 1
  rw [Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp (H.unitary k)

theorem gradient (b : Bool) (a : ℤ) (p : Polynomials n) (hp : SiegelSymmetric.Symmetric p)
    (h₀ : D.embed b a p = 0) (i : Slot (Fin n)) :
    D.embed b a (pderiv i p) = 0 := by
  have hb : Stable L ⊥ := by
    intro k v hv
    rw [Submodule.mem_bot] at hv
    rw [hv,map_zero]
    exact Submodule.zero_mem _
  have hr (r t : Fin n) : D.embed b a (field (row r t) p) = 0 := by
    suffices h : D.embed b a (field (row r t) p) ∈ (⊥ : Submodule ℂ L.X) by
      rwa [Submodule.mem_bot] at h
    apply D.congruence_rows H.rotations b a ⊥ hb r t p
    rw [Submodule.mem_comap,Submodule.mem_bot]
    exact h₀
  obtain ⟨v,s⟩ := i
  apply (D.vanishes b a _).mpr
  intro x
  let w : Fin n → ℂ := fun j ↦ eval (D.point b x) (pderiv (v,j) p)
  suffices hw : w = 0 from congrFun hw s
  have he : D.orientation b x *ᵥ w = 0 := by
    funext i
    have h := (D.vanishes b a _).mp (hr i v) x
    apply (mul_eq_zero.mp (show 2 * (D.orientation b x *ᵥ w) i = 0 from ?_)).resolve_left
      two_ne_zero
    simpa only [sym_row hp,map_sum,map_mul,D.at_entry,w,map_ofNat,Matrix.mulVec,dotProduct,
      Finset.mul_sum,mul_assoc] using h
  rw [← Matrix.one_mulVec w,← Matrix.mem_unitaryGroup_iff'.mp (D.unitary H b x),
    ← Matrix.mulVec_mulVec,he,Matrix.mulVec_zero]

end Picture

end BMSZ.Theory.SiegelSymSpectrum
