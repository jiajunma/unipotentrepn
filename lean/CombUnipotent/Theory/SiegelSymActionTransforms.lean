import CombUnipotent.Theory.SiegelSymActionRotated

/-! # Detecting a compact transform by the Fischer form -/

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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

theorem symmetric (A : Fin n → Fin n → ℂ) {p : Polynomials n}
    (hp : SiegelSymmetric.Symmetric p) :
    SiegelSymmetric.Symmetric (Motion.apply (tensor A) p) := by
  intro r t
  rw [chain,chain,Fintype.sum_prod_type,Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [tensor,mul_comm (A t j),hp i j]

def transform (b : Bool) (M : MatrixSpace n) (p : Polynomials n) :=
  Motion.apply (tensor (orientMatrix b M)) p

def transforms (b : Bool) (p : Polynomials n) :=
  Submodule.span ℂ {q | ∃ M ∈ Matrix.unitaryGroup (Fin n) ℂ, transform b M p = q}

theorem generated_map (h : D.ViaCongruence) (b : Bool) (a : ℤ) (p : Polynomials n) :
    generated L (D.embed b a p) ≤ (transforms b p).map (D.embed b a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  obtain ⟨M,hu,hm⟩ := h k
  change L.τ k.val (D.embed b a p) ∈ _
  rw [D.pullback_matrix b a p k M hm]
  apply Submodule.smul_mem
  exact ⟨_,Submodule.subset_span ⟨M,hu,rfl⟩,rfl⟩

theorem sym_transforms (b : Bool) {p : Polynomials n} (hp : SiegelSymmetric.Symmetric p) :
    transforms b p ≤ space n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨M,_,rfl⟩
  exact symmetric _ hp

theorem detects {b : Bool} {p q : Polynomials n} (hq : q ∈ transforms b p) (hn : q ≠ 0) :
    ∃ M ∈ Matrix.unitaryGroup (Fin n) ℂ, pairing p (transform b M q) ≠ 0 := by
  by_contra! he
  have hz : ∀ r ∈ transforms b p, pairing r q = 0 := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨M,hu,rfl⟩ := hw
      have ht : Mᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        change Mᴴ * (Mᴴ)ᴴ = 1
        rw [Matrix.conjTranspose_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff'.mp hu
      rw [transform,transpose_tensor,opposite_matrix]
      exact he _ ht
    | zero => exact zero_left _
    | add _ _ _ _ h₁ h₂ => rw [add_left,h₁,h₂,add_zero]
    | smul c _ _ h₁ => rw [smul_left,h₁,mul_zero]
  exact Fischer.nonzero hn (hz _ hq)

end Picture

end BMSZ.Theory.SiegelSymSpectrum
