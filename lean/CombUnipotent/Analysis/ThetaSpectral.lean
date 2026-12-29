import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Linarith

/-!
# A trace estimate for finite-dimensional representations

Only real parts of eigenvalues enter the estimate. In particular the
endomorphism under consideration need not be semisimple or normal.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {T U : Module.End ℂ W} {z : ℂ}

theorem common_vector (h : T.HasEigenvalue z) (c : Commute T U) :
    ∃ a : ℂ, ∃ x : W, x ≠ 0 ∧ T x = z • x ∧ U x = a • x := by
  let S := T.eigenspace z
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr h
  have hs (x : W) (hx : x ∈ S) : U x ∈ S := by
    apply Module.End.mem_eigenspace_iff.mpr
    rw [show T (U x) = U (T x) from DFunLike.congr_fun c.eq x,
      Module.End.mem_eigenspace_iff.mp hx, map_smul]
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue (U.restrict hs)
  obtain ⟨x,hx,hn⟩ := ha.exists_hasEigenvector
  exact ⟨a,x,fun e ↦ hn (Subtype.ext e), Module.End.mem_eigenspace_iff.mp x.prop,
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)⟩

theorem trace_nonneg (h : ∀ z : ℂ, T.HasEigenvalue z → 0 ≤ z.re) :
    0 ≤ (trace ℂ W T).re := by
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits T.charpoly)]
  have aux (s : Multiset ℂ) (hs : ∀ z ∈ s, 0 ≤ z.re) : 0 ≤ s.sum.re := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      rw [Multiset.sum_cons, Complex.add_re]
      exact add_nonneg (hs _ (Multiset.mem_cons_self _ _))
        (ih (fun a ha ↦ hs a (Multiset.mem_cons_of_mem ha)))
  exact aux _ fun z hz ↦ h z ((Module.End.hasEigenvalue_iff_isRoot_charpoly T z).mpr
    ((Polynomial.mem_roots (charpoly_monic T).ne_zero).mp hz))

theorem trace_lower (b : ℝ) (h : ∀ z : ℂ, T.HasEigenvalue z → b ≤ z.re) :
    (finrank ℂ W : ℝ) * b ≤ (trace ℂ W T).re := by
  have he : 0 ≤ (trace ℂ W (T - (b:ℂ) • LinearMap.id)).re := by
    apply trace_nonneg
    intro a ha
    obtain ⟨x,hx,hn⟩ := ha.exists_hasEigenvector
    have hm := Module.End.mem_eigenspace_iff.mp hx
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,sub_eq_iff_eq_add,
      ← add_smul] at hm
    have hh := h (a+b) (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hm,hn⟩)
    simpa using hh
  simpa [LinearMap.trace_id, sub_nonneg, mul_comm] using he

theorem trace_upper (b : ℝ) (h : ∀ z : ℂ, T.HasEigenvalue z → z.re ≤ b) :
    (trace ℂ W T).re ≤ (finrank ℂ W : ℝ) * b := by
  have he : (finrank ℂ W : ℝ) * -b ≤ (trace ℂ W (-T)).re := by
    apply trace_lower
    intro a ha
    obtain ⟨x,hx,hn⟩ := ha.exists_hasEigenvector
    have hm := Module.End.mem_eigenspace_iff.mp hx
    rw [LinearMap.neg_apply,neg_eq_iff_eq_neg,← neg_smul] at hm
    have hh := h (-a) (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hm,hn⟩)
    rw [Complex.neg_re] at hh
    linarith
  simpa using he

/-- A two-sided spectral bound and trace zero bound the second moment. -/
theorem trace_square_upper (a b : ℝ) (ht : trace ℂ W T = 0)
    (h : ∀ z : ℂ, T.HasEigenvalue z → -a ≤ z.re ∧ z.re ≤ b) :
    (trace ℂ W (T * T)).re ≤ (finrank ℂ W : ℝ) * (a * b) := by
  let U := T * T - ((b-a:ℝ) : ℂ) • T
  have he : (trace ℂ W U).re ≤ (finrank ℂ W : ℝ) * (a*b) := by
    apply trace_upper
    intro t h₀
    have hc : Commute U T := (Commute.refl T |>.mul_left (Commute.refl T)).sub_left
      ((Commute.refl T).smul_left _)
    obtain ⟨z,x,hx,hu,hz⟩ := common_vector h₀ hc
    have hm := h z (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hz,hx⟩)
    have ht : t = z*z - ((b-a:ℝ):ℂ)*z := by
      apply smul_left_injective ℂ hx
      change t • x = (z*z - ((b-a:ℝ):ℂ)*z) • x
      rw [← hu, sub_smul, mul_smul, mul_smul]
      simp only [U, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        hz, map_smul]
    rw [ht, Complex.sub_re, Complex.mul_re, Complex.re_ofReal_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hm.1) (sub_nonneg.mpr hm.2),
      sq_nonneg z.im]
  simpa [U,ht] using he

end BMSZ.Analysis.SectionTen.HarishChandra
