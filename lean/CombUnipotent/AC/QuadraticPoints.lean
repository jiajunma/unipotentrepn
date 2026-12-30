import CombUnipotent.AC.QuadraticEquations

/-! # Transport at PBW points of the actual two-sided quotients -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module Counting.Continuation Saturation Saturation.Rees Theory.MixedBound MvPolynomial
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open scoped Classical

private theorem character_substitution {A ι : Type} [CommRing A] [Algebra ℂ A]
    (χ : A →ₐ[ℂ] ℂ) (v : ι → A) (p : MvPolynomial ι ℂ) :
    eval (χ ∘ v) p = χ (aeval v p) := by
  have e : aeval (χ ∘ v) = χ.comp (aeval v) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  exact DFunLike.congr_fun e p

variable {R L D : Type} [Ring R] [Algebra ℂ R] [AddCommGroup L] [Module ℂ L]
  [Ring D] [Algebra ℂ D] (P : AV.PBW L R) (I : TwoSidedIdeal R)
  (F : ℕ → Submodule ℂ D) [SetLike.GradedMonoid F] (h : Monotone F)
  (comm : ∀ x y : Reduction F h, x * y = y * x)
  (ψ : R →ₗ[ℂ] D) (degree : ∀ x ∈ P.filt.V, ψ x ∈ F 2)
  (unital : ψ 1 = 1)
  (prod : (∀ a b, ψ (a*b) = ψ a * ψ b) ∨ (∀ a b, ψ (a*b) = ψ b * ψ a))
  (H : Submodule Dᵐᵒᵖ D)

/-- Restrict the quadratic symbols to Lie generators in the project's PBW coordinates. -/
def lieSymbols : L →ₗ[ℂ] Reduction F h :=
  (secondSymbol P.filt F h ψ degree).comp P.gen

private theorem actual_kernel (u : R) :
    u ∈ I ↔ Ideal.Quotient.mkₐ ℂ I.asIdeal u = 0 := by
  rw [← TwoSidedIdeal.mem_asIdeal,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]

include unital prod in
theorem source_point (inside : ∀ u ∈ I, ψ u ∈ H)
    (χ : Reduction F h →ₐ[ℂ] ℂ) (hc : symbolIdeal F h H comm ≤ RingHom.ker χ.toRingHom) :
    χ.toLinearMap.comp (lieSymbols P F h ψ degree) ∈ P.variety I := by
  let φ := Ideal.Quotient.mkₐ ℂ I.asIdeal
  let _ := PBWImage.commRing P.filt φ
  let _ := commutativeReduction F h comm
  refine ⟨χ.toLinearMap.comp (secondSymbol P.filt F h ψ degree),rfl,fun p hp ↦ ?_⟩
  have eqn := (PBWImage.equations P.filt φ I (actual_kernel I) p).mpr hp
  have mem := source_equations P.filt φ F h comm ψ degree unital prod H
    (coordinates P.filt).choose (fun u hu ↦ inside u ((actual_kernel I u).mpr hu)) p eqn
  exact (character_substitution χ
    (secondSymbol P.filt F h ψ degree ∘ (coordinates P.filt).choose) p).trans (hc mem)

include unital prod in
theorem target_point (outside : ∀ u, ψ u ∈ H → u ∈ I)
    (strict : ∀ i u, u ∈ P.filt.V^(i+1) → ∀ y ∈ F (2*i+1), ψ u - y ∈ H →
      ∃ v, ψ v ∈ H ∧ u - v ∈ P.filt.V^i) (ξ : Dual ℂ L) (hξ : ξ ∈ P.variety I)
    (p : MvPolynomial L ℂ) :
    letI := commutativeReduction F h comm
    aeval (lieSymbols P F h ψ degree) p ∈ symbolIdeal F h H comm → eval ξ p = 0 := by
  let φ := Ideal.Quotient.mkₐ ℂ I.asIdeal
  let _ := PBWImage.commRing P.filt φ
  let _ := commutativeReduction F h comm
  intro hp
  obtain ⟨χ,rfl⟩ := (PBWImage.variety_iff φ P I (actual_kernel I) ξ).mp hξ
  have eqn := target_equations P.filt φ F h comm ψ degree unital prod H P.gen
    (fun u hu ↦ (actual_kernel I u).mp (outside u hu)) strict p hp
  exact (character_substitution χ (PBWImage.principal P.filt φ ∘ P.gen) p).trans
    (by rw [eqn,map_zero])

end BMSZ.AC.IdealTransfer
