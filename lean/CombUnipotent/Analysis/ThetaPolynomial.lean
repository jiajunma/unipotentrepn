import CombUnipotent.Analysis.ThetaFactorCompact
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Uniform spectra on subquotients

A polynomial relation on a finite generating space will be propagated
to the full compact finite module. It then descends to all its algebraic
subquotients, which need not be finite-dimensional.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra
open Module LinearMap Polynomial

variable {E X : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
  {M N : Submodule ℂ E} {A : Module.End ℂ E} {B : Module.End ℂ X}

theorem eval_intertwine (T : E →ₗ[ℂ] X) (hs : ∀ x ∈ M, A x ∈ M)
    (h : ∀ x ∈ M, T (A x) = B (T x)) (p : Polynomial ℂ) {x : E} (hx : x ∈ M) :
    T (aeval A p x) = aeval B p (T x) := by
  have hp (n : ℕ) : T ((A^n) x) = (B^n) (T x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,ih (hs x hx),h x hx]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,aeval_C,aeval_C,aeval_X_pow,aeval_X_pow,
      mul_apply_eq_comp,mul_apply_eq_comp,Module.algebraMap_end_apply,Module.algebraMap_end_apply,
      map_smul,hp]

theorem annihilator (A : Module.End ℂ E) (M : Submodule ℂ E) [FiniteDimensional ℂ M]
    (h : ∀ x ∈ M, A x ∈ M) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ x ∈ M, aeval A p x = 0 := by
  let B := A.restrict h
  refine ⟨B.charpoly,(charpoly_monic B).ne_zero,fun x hx ↦ ?_⟩
  have he := eval_intertwine (M := ⊤) (A := B) (B := A) M.subtype
    (fun _ _ ↦ Submodule.mem_top) (fun _ _ ↦ rfl) B.charpoly
    (x := ⟨x,hx⟩) (Submodule.mem_top)
  rw [B.aeval_self_charpoly,LinearMap.zero_apply,map_zero] at he
  exact he.symm

theorem Factor.annihilator (F : Factor N M X) (h : Respects N M A)
    {p : Polynomial ℂ} (hp : ∀ x ∈ M, aeval A p x = 0) : aeval (F.op A) p = 0 := by
  ext x
  have e := eval_intertwine F.q h.2 (B := F.op A) (fun _ hy ↦ (F.project h hy).symm)
    p (F.section_mem x)
  rw [hp _ (F.section_mem x),map_zero,F.right] at e
  exact e.symm

theorem spectral_lower {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {X : Type} [AddCommGroup X] [Module ℂ X] (T : Module.End ℂ X),
      aeval T p = 0 → ∀ z : ℂ, T.HasEigenvalue z → -c ≤ z.re := by
  obtain ⟨b,hb⟩ := (p.roots.toFinset.finite_toSet.image fun z : ℂ ↦ -z.re).bddAbove
  refine ⟨max b 0,le_max_right _ _,?_⟩
  intro X _ _ T ht z hz
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  have hm := Module.End.aeval_apply_of_hasEigenvector (p := p) hx
  rw [ht,LinearMap.zero_apply] at hm
  have he : p.eval z = 0 := (smul_eq_zero.mp hm.symm).resolve_right hx.2
  have hl : -z.re ≤ b := hb ⟨z,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hp).mpr he),rfl⟩
  exact neg_le.mp (hl.trans (le_max_left b 0))

end BMSZ.Analysis.SectionTen.HarishChandra
