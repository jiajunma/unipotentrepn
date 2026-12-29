import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Restrictions and ranks in a four-term exact sequence -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.WeightSequence
open Module
open scoped Classical

theorem four_term_rank {k A B : Type} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {C : Type} [AddCommGroup C] [Module k C]
    {D : Type} [AddCommGroup D] [Module k D]
    (i : A →ₗ[k] B) (f : B →ₗ[k] C) (p : C →ₗ[k] D)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hl : i.range = f.ker) (hr : f.range = p.ker)
    (hb : FiniteDimensional k B) (hd : FiniteDimensional k D) :
  FiniteDimensional k C ∧
        finrank k A + finrank k C = finrank k B + finrank k D :=
  by
    haveI hk : FiniteDimensional k p.ker := by
      rw [← hr]
      infer_instance
    haveI hpr : FiniteDimensional k p.range := by
      infer_instance
    haveI hq : FiniteDimensional k (C ⧸ p.ker) :=
      Module.Finite.of_surjective p.quotKerEquivRange.symm.toLinearMap
        p.quotKerEquivRange.symm.surjective
    haveI hc : FiniteDimensional k C :=
      Module.Finite.of_submodule_quotient p.ker
    refine ⟨hc, ?_⟩
    have h1 := f.finrank_range_add_finrank_ker
    rw [← hl, LinearMap.finrank_range_of_inj hi] at h1
    have h2 := p.finrank_range_add_finrank_ker
    rw [← hr, LinearMap.range_eq_top.mpr hp, finrank_top] at h2
    omega

theorem injective_on {k A B : Type} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B]
    (f : A →ₗ[k] B) {U : Submodule k A} {V : Submodule k B}
    (hf : ∀ x ∈ U, f x ∈ V) (hi : Function.Injective f) :
  Function.Injective (f.restrict hf) :=
  by
    intro x y hxy
    apply Subtype.ext
    apply hi
    exact congrArg Subtype.val hxy

theorem surjective_on {k A B : Type} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B]
    (f : A →ₗ[k] B) {U : Submodule k A} {V : Submodule k B}
    (hf : ∀ x ∈ U, f x ∈ V) (hs : Function.Surjective f)
    (lift : ∀ x, f x ∈ V → ∃ y ∈ U, f y = f x) :
  Function.Surjective (f.restrict hf) :=
  by
    intro v
    obtain ⟨x, hx⟩ := hs v.val
    have hxV : f x ∈ V := by
      rw [hx]
      exact v.property
    obtain ⟨y, hyU, hyf⟩ := lift x hxV
    refine ⟨⟨y, hyU⟩, ?_⟩
    apply Subtype.ext
    change f y = v.val
    exact hyf.trans hx

theorem exact_on {k A B : Type} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {C : Type} [AddCommGroup C] [Module k C]
    (i : A →ₗ[k] B) (f : B →ₗ[k] C)
    {U : Submodule k A} {V : Submodule k B} {W : Submodule k C}
    (hi : ∀ x ∈ U, i x ∈ V) (hf : ∀ y ∈ V, f y ∈ W)
    (he : i.range = f.ker) (lift : ∀ x, i x ∈ V → ∃ y ∈ U, i y = i x) :
  (i.restrict hi).range = (f.restrict hf).ker :=
  by
    apply Submodule.ext
    intro y
    constructor
    · intro hy
      rcases hy with ⟨x, hx⟩
      have hix : i x.val ∈ i.range := ⟨x.val, rfl⟩
      rw [he] at hix
      change (f.restrict hf) y = 0
      apply Subtype.ext
      change f y.val = 0
      have hxy : i x.val = y.val := congrArg Subtype.val hx
      rw [← hxy]
      exact hix
    · intro hy
      have hy' : (f.restrict hf) y = 0 := hy
      have hfy : f y.val = 0 := by
        have hval := congrArg (fun z : W => (z : C)) hy'
        exact hval
      have hyker : y.val ∈ f.ker := hfy
      rw [← he] at hyker
      rcases hyker with ⟨x, hx⟩
      have hxV : i x ∈ V := by
        rw [hx]
        exact y.prop
      rcases lift x hxV with ⟨u, huU, hu⟩
      refine ⟨⟨u, huU⟩, ?_⟩
      apply Subtype.ext
      change i u = y.val
      exact hu.trans hx

end BMSZ.Counting.Continuation.AV.WeightSequence
