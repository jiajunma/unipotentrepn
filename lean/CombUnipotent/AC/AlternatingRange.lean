import CombUnipotent.Orbit.ParabolicForm
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Even rank of alternating forms and relations on finite unions -/

namespace BMSZ.AC.Boundary
open Module LinearMap BMSZ.Orbit

theorem skew_range_even {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : LinearMap.BilinForm ℂ V) (hb : ∀ x y, B x y = -B y x) :
  finrank ℂ B.range % 2 = 0 :=
  by
    obtain ⟨P, hp⟩ := B.ker.exists_isCompl
    have hnd : (B.restrict P).Nondegenerate := by
      apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
      intro x hx
      have hxker : x.val ∈ B.ker := by
        apply LinearMap.mem_ker.mpr
        apply LinearMap.ext
        intro y
        change B x.val y = 0
        have hy : y ∈ B.ker ⊔ P := by
          rw [hp.sup_eq_top]
          trivial
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hy
        have hu' : B x.val u = 0 := by
          have hu0 : B u x.val = 0 := by
            have h := congrArg (fun f : V →ₗ[ℂ] ℂ => f x.val) (LinearMap.mem_ker.mp hu)
            simpa using h
          rw [hb x.val u, hu0, neg_zero]
        have hv' : B x.val v = 0 := hx ⟨v, hv⟩
        rw [← huv, map_add, hu', hv', add_zero]
      refine Subtype.ext ?_
      exact Submodule.disjoint_def.mp hp.disjoint x.val hxker x.prop
    have hP : finrank ℂ P % 2 = 0 := by
      apply BMSZ.Orbit.skew_even hnd
      intro x y
      exact hb x.val y.val
    have hdim : finrank ℂ B.range = finrank ℂ P := by
      have h1 := B.finrank_range_add_finrank_ker
      have h2 := Submodule.finrank_add_eq_of_isCompl hp
      omega
    rw [hdim]
    exact hP

theorem union_relation {X ι : Type} {n : ℕ} (S : ι → Set X) (f : X → Fin n → ℂ)
    (I : Finset ι)
    (h : ∀ i ∈ I, ∃ p : MvPolynomial (Fin n) ℂ, p ≠ 0 ∧
      ∀ x ∈ S i, MvPolynomial.eval (f x) p = 0) :
  ∃ p : MvPolynomial (Fin n) ℂ, p ≠ 0 ∧
        ∀ x, (∃ i ∈ I, x ∈ S i) → MvPolynomial.eval (f x) p = 0 :=
  by
    classical
    induction I using Finset.induction_on with
    | empty =>
        refine ⟨1, one_ne_zero, ?_⟩
        intro x hx
        rcases hx with ⟨i, hi, _⟩
        simp at hi
    | @insert i I hi ih =>
        obtain ⟨p, hp0, hp⟩ := h i (Finset.mem_insert_self i I)
        obtain ⟨q, hq0, hq⟩ :=
          ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
        refine ⟨p * q, mul_ne_zero hp0 hq0, ?_⟩
        intro x hx
        rw [map_mul]
        rcases hx with ⟨j, hj, hxj⟩
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          rw [hp x hxj, zero_mul]
        · rw [hq x ⟨j, hj, hxj⟩, mul_zero]

end BMSZ.AC.Boundary
