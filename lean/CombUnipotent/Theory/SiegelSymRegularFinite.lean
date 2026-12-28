import CombUnipotent.Theory.SiegelSymRegularSection

/-! # The regular algebra consists of right-finite functions -/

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
open Tube (FiniteFunction)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

theorem compact_finite {V : Submodule ℂ L.X} (B : ScalarSection u ψ L) (hs : Stable L V)
    (ht : FiniteDimensional ℂ V) {v : L.X} (hv : v ∈ V) :
    FiniteFunction (B.compact v) := by
  let l : L.X →ₗ[ℂ] (R.native.K → ℂ) :=
    { toFun := fun w ↦ B.compact w
      map_add' := fun x y ↦ by rw [map_add]; rfl
      map_smul' := fun c x ↦ by rw [map_smul]; rfl }
  refine ⟨(B.compact v).continuous,V.map l,Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp ht).map l),?_⟩
  intro k
  exact ⟨_,hs k v hv,funext fun x ↦ SiegelFourier.translate B v x k⟩

theorem finite_untwist {v : L.X} (hv : FiniteFunction (B.compact v)) :
    FiniteFunction (D.untwist v) := by
  have hc : Continuous D.twist := by
    rw [show ⇑D.twist = _ from funext D.twist_at]
    exact (B.compact _).continuous
  let ρ : R.native.K →* ℂ :=
    { toFun := fun x ↦ (D.twist x)⁻¹
      map_one' := by simp
      map_mul' := by intro x y; rw [map_mul,mul_inv] }
  exact (Tube.FiniteFunction.character ρ (hc.inv₀ (monoid_ne _))).mul hv

variable (H : D.Data)
include H

theorem regular_finite {f : R.native.K → ℂ} (hf : f ∈ D.regular H) :
    FiniteFunction f := by
  obtain ⟨a,p,_,rfl⟩ := D.regular_section H hf
  exact D.finite_untwist (compact_finite B (stable_generated _) (H.finite false a p) (contains _))

theorem regular_translate {f : R.native.K → ℂ} (hf : f ∈ D.regular H) (k : R.native.K) :
    (fun x ↦ f (x*k)) ∈ D.regular H := by
  obtain ⟨a,p,_,rfl⟩ := D.regular_section H hf
  obtain ⟨M,_,hm⟩ := H.via k
  let q := transform false M p
  let c := D.δ k ^ (-a)
  have he : (fun x ↦ D.untwist (D.embed false a p) (x*k)) =
      (fun _ ↦ c) * D.untwist (D.embed false a q) := by
    funext x
    rw [untwist,← SiegelFourier.translate]
    change _ * B.compact (L.τ k.val _) x = _
    rw [D.pullback_matrix false a p k _ hm,map_smul,smul_apply,smul_eq_mul,map_mul,
      Pi.mul_apply,untwist]
    change _ * (D.twist k * c * B.compact (D.embed false a q) x) = _
    rw [mul_inv]
    field_simp [monoid_ne]
  rw [he]
  exact (D.regular H).mul_mem ((D.regular H).algebraMap_mem _) (D.untwist_embed H _ _)

end Picture

end BMSZ.Theory.SiegelSymSpectrum
