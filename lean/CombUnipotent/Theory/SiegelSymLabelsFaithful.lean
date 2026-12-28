import CombUnipotent.Theory.SiegelSymLabelsGradient

/-! # Faithful restriction and simple compact subspaces -/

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

variable (H : D.Data) (b : Bool) (a : ℤ)
include H

theorem faithful {p : Polynomials n} (hp : SiegelSymmetric.Symmetric p)
    (h₀ : D.embed b a p = 0) : p = 0 := by
  let T : Polynomials n → Prop := fun q ↦
    SiegelSymmetric.Symmetric q ∧ D.embed b a q = 0
  refine differential_test (T := T) (D.point b 1)
    (fun q h ↦ (D.vanishes b a q).mp h.2 1) ?_ ⟨hp,h₀⟩
  intro q h i
  refine ⟨?_,D.gradient H b a q h.1 h.2 i⟩
  intro r t
  rw [pderiv_comm (r,t),pderiv_comm (t,r),h.1 r t]

theorem injective : Set.InjOn (D.embed b a) (space n : Set (Polynomials n)) := by
  intro p hp q hq he
  apply sub_eq_zero.mp
  apply D.faithful H b a ((space n).sub_mem hp hq)
  rw [map_sub,he,sub_self]

theorem nonzero {p : Polynomials n} {x : Fin n → ℤ} (hp : Model p x) :
    D.embed b a p ≠ 0 :=
  fun h ↦ hp.ne (D.faithful H b a hp.sym h)

theorem simple {p : Polynomials n} {x : Fin n → ℤ} (hp : Model p x) :
    Simple L (generated L (D.embed b a p)) := by
  refine ⟨stable_generated _,H.finite b a p,
    (generated L _).ne_bot_iff.mpr ⟨_,contains _,D.nonzero H b a hp⟩,?_⟩
  intro W hw hs hn
  exact generated_le hs (D.generator b a H.rotations H.via hp hw hs hn)

end Picture

end BMSZ.Theory.SiegelSymSpectrum
