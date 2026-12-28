import CombUnipotent.Theory.SiegelSymComplementIdentify
import CombUnipotent.Theory.GoodIntegralOscillatorTubeExhaustive

/-! # The untwisted coordinate algebra of the symmetric orbit -/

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
open Skew.Compact (column)
open Matrix (fromBlocks)
open Analysis.OpenCell.Compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

def algebra : Subalgebra ℂ (R.native.K → ℂ) where
  carrier := {f | ∃ p : Polynomials n, SiegelSymmetric.Symmetric p ∧
    ∀ x, eval (D.point false x) p = f x}
  mul_mem' := by
    rintro f g ⟨p,hp,hf⟩ ⟨q,hq,hg⟩
    exact ⟨p*q,sym_mul hp hq,fun x ↦ by rw [map_mul,hf,hg,Pi.mul_apply]⟩
  add_mem' := by
    rintro f g ⟨p,hp,hf⟩ ⟨q,hq,hg⟩
    exact ⟨p+q,(space n).add_mem hp hq,fun x ↦ by rw [map_add,hf,hg,Pi.add_apply]⟩
  algebraMap_mem' := fun c ↦ ⟨C c,by intro i j; simp,fun _ ↦ eval_C c⟩

theorem constant (c : ℂ) : (fun _ ↦ c) ∈ D.algebra :=
  (D.algebra).algebraMap_mem c

theorem entries_polynomial (i j : Fin n) :
    (fun x ↦ D.coords x i j) ∈ D.algebra := by
  exact ⟨entry i j,SiegelJacobi.entry_sym i j,fun x ↦ D.at_entry false x i j⟩

theorem polynomial_det {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : R.native.K → Matrix ι ι ℂ} (hm : ∀ i j, (fun x ↦ M x i j) ∈ D.algebra) :
    (fun x ↦ (M x).det) ∈ D.algebra := by
  simp only [Matrix.det_apply']
  have he (σ : Equiv.Perm ι) :
      (fun x ↦ ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, M x (σ i) i) ∈ D.algebra := by
    have h := (D.algebra).prod_mem (t := Finset.univ)
      (f := fun i x ↦ M x (σ i) i) (fun i _ ↦ hm _ _)
    simp only [Finset.prod_fn] at h
    exact (D.algebra).mul_mem (D.constant _) h
  simpa only [Finset.sum_fn] using
    (D.algebra).sum_mem (t := Finset.univ) (fun σ _ ↦ he σ)

theorem polynomial_adjugate (i j : Fin n) :
    (fun x ↦ (D.coords x).adjugate i j) ∈ D.algebra := by
  simp only [Matrix.adjugate_apply]
  apply D.polynomial_det (M := fun x ↦ (D.coords x).updateRow j (Pi.single i 1))
  intro r t
  by_cases h : r = j
  · simp only [Matrix.updateRow_apply,ite_eq_left h]
    exact D.constant _
  simp only [Matrix.updateRow_apply,ite_eq_right h]
  exact D.entries_polynomial _ _

end Picture

end BMSZ.Theory.SiegelSymSpectrum
