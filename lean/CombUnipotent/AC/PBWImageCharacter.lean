import CombUnipotent.AC.PBWImageEquations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Characters of the actual special fibre and the PBW point set -/

noncomputable section

namespace BMSZ.AC.Saturation.PBWImage
open Module Counting.Continuation AV Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open scoped Classical

variable {R A : Type} [Ring R] [Algebra ℂ R] [Ring A] [Algebra ℂ A]
  (B : Filtered R) (φ : R →ₐ[ℂ] A)

open MvPolynomial

def functional (χ : Fibre B φ →ₐ[ℂ] ℂ) : Dual ℂ B.V :=
  χ.toLinearMap.comp (principal B φ)

theorem character_eval (χ : Fibre B φ →ₐ[ℂ] ℂ) (p : Poly B.V) :
    χ (evaluation B φ p) = eval ((functional B φ χ).comp (coordinates B).choose) p := by
  have e : χ.comp (evaluation B φ) = aeval ((functional B φ χ).comp (coordinates B).choose) := by
    ext a
    rw [AlgHom.comp_apply,evaluation_X,aeval_X]
    rfl
  exact DFunLike.congr_fun e p

theorem factor (I : TwoSidedIdeal R) (ker : ∀ r, r ∈ I ↔ φ r = 0) (ℓ : Dual ℂ B.V)
    (h : ∀ p : Poly B.V, p • identity_symbol B ∈ graded_ideal B I.asIdeal →
      eval (ℓ.comp (coordinates B).choose) p = 0) :
    ∃ χ : Fibre B φ →ₐ[ℂ] ℂ, functional B φ χ = ℓ := by
  let _ := commRing B φ
  let f : Poly B.V →ₐ[ℂ] ℂ := aeval (ℓ.comp (coordinates B).choose)
  have hf : RingHom.ker (evaluation B φ).toRingHom ≤ RingHom.ker f.toRingHom :=
    fun p hp ↦ h p ((equations B φ I ker p).mp hp)
  refine ⟨AlgHom.liftOfSurjective _ (evaluation_onto B φ) f hf,?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := (coordinates B).choose_spec x
  change AlgHom.liftOfSurjective _ (evaluation_onto B φ) f hf
    (principal B φ ((coordinates B).choose a)) = _
  rw [← evaluation_X,AlgHom.liftOfSurjective_apply]
  exact aeval_X _ _

variable {L : Type} [AddCommGroup L] [Module ℂ L] (P : PBW L R)

def point (χ : Fibre P.filt φ →ₐ[ℂ] ℂ) : Dual ℂ L :=
  (functional P.filt φ χ).comp P.gen

theorem variety_iff (I : TwoSidedIdeal R) (ker : ∀ r, r ∈ I ↔ φ r = 0) (ξ : Dual ℂ L) :
    ξ ∈ P.variety I ↔ ∃ χ : Fibre P.filt φ →ₐ[ℂ] ℂ, point φ P χ = ξ := by
  constructor
  · rintro ⟨ℓ,rfl,hℓ⟩
    obtain ⟨χ,rfl⟩ := factor P.filt φ I ker ℓ hℓ
    exact ⟨χ,rfl⟩
  rintro ⟨χ,rfl⟩
  refine ⟨functional P.filt φ χ,rfl,fun p hp ↦ ?_⟩
  rw [← character_eval,(equations P.filt φ I ker p).mpr hp,map_zero]

theorem point_injective : Function.Injective (point φ P) := by
  intro χ ψ e
  have h : functional P.filt φ χ = functional P.filt φ ψ := by
    apply LinearMap.ext
    intro x
    suffices ∀ y (hy : y ∈ P.filt.V),
        functional P.filt φ χ ⟨y,hy⟩ = functional P.filt φ ψ ⟨y,hy⟩ from this x.val x.prop
    intro y
    by_cases hy : y ∈ P.filt.V
    swap
    · exact fun h ↦ (hy h).elim
    have h' := hy
    rw [P.span] at h'
    clear hy
    induction h' using Submodule.span_induction with
    | mem y h =>
      rcases Set.mem_insert_iff.mp h with rfl|⟨u,rfl⟩
      · intro hu
        change χ (principal P.filt φ ⟨1,hu⟩) = ψ (principal P.filt φ ⟨1,hu⟩)
        rw [principal_one,map_zero,map_zero]
      · intro _
        exact DFunLike.congr_fun e u
    | zero => intro _; exact (map_zero _).trans (map_zero _).symm
    | add u v hu hv ih jh =>
      intro ha
      have hu' : u ∈ P.filt.V := by rwa [P.span]
      have hv' : v ∈ P.filt.V := by rwa [P.span]
      change functional P.filt φ χ (⟨u,hu'⟩ + ⟨v,hv'⟩) =
        functional P.filt φ ψ (⟨u,hu'⟩ + ⟨v,hv'⟩)
      rw [map_add,map_add,ih hu',jh hv']
    | smul c u hu ih =>
      intro _
      have hu' : u ∈ P.filt.V := by rwa [P.span]
      change functional P.filt φ χ (c • (⟨u,hu'⟩ : P.filt.V)) =
        functional P.filt φ ψ (c • (⟨u,hu'⟩ : P.filt.V))
      rw [map_smul,map_smul,ih hu']
  apply AlgHom.ext
  intro u
  obtain ⟨p,rfl⟩ := evaluation_onto P.filt φ u
  rw [character_eval,character_eval,h]

end BMSZ.AC.Saturation.PBWImage
