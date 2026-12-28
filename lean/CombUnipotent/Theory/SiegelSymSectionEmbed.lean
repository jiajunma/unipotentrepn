import CombUnipotent.Theory.SiegelSymSectionCharacter

/-! # The two embeddings in the actual compact section space -/

noncomputable section

namespace BMSZ.Theory.SiegelSymGeometry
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
open ClassicalGroup.Family.SiegelFactors
open SiegelSymSpectrum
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
open Fischer
open Tube (FiniteFunction star)
open SiegelSymmetric (Slot)
open MvPolynomial

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace GradeBasis
variable (e : GradeBasis R n)
open Analysis.OpenCell.Compact
open MvPolynomial
variable (B : ScalarSection u ψ L) (T : Twist u ψ)

theorem exists_section (b : Bool) (a : ℤ) (p : Polynomials n) :
    ∃ v, ∀ x, B.compact v x = e.value T b a p x := by
  have h := e.finite T b a p
  let f : C(R.native.K,ℂ) := ⟨_,h.cont⟩
  have hf : f ∈ Set.range B.compact := by
    refine (B.full f).mpr ⟨FineSections.smooth (f := f) h.finite (fun _ h ↦ h),?_⟩
    intro y x
    exact e.covariant T b a p y x
  obtain ⟨v,hv⟩ := hf
  exact ⟨v,fun x ↦ DFunLike.congr_fun hv x⟩

def embed (b : Bool) (a : ℤ) : Polynomials n →ₗ[ℂ] L.X where
  toFun p := (e.exists_section B T b a p).choose
  map_add' p q := by
    apply B.inj
    apply ContinuousMap.ext
    intro x
    rw [map_add,add_apply,(e.exists_section B T b a (p+q)).choose_spec,
      (e.exists_section B T b a p).choose_spec,(e.exists_section B T b a q).choose_spec]
    simp only [value,map_add,mul_add]
  map_smul' c p := by
    apply B.inj
    apply ContinuousMap.ext
    intro x
    rw [map_smul,smul_apply,(e.exists_section B T b a (c • p)).choose_spec,
      (e.exists_section B T b a p).choose_spec]
    simp only [value,smul_eq_C_mul,map_mul,eval_C,RingHom.id_apply,smul_eq_mul,mul_left_comm]

def picture : Picture B n where
  Z x j := e.Z u x j.1 j.2
  sym x i j := e.symmetric u x i j
  twist := T.χ
  δ := delta R
  embed := e.embed B T
  evaluate b a p := (e.exists_section B T b a p).choose_spec

end GradeBasis

end BMSZ.Theory.SiegelSymGeometry
