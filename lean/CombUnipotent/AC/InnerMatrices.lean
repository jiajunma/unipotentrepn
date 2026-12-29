import CombUnipotent.AC.InnerExponential
import CombUnipotent.AC.NaturalAction
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! # Inner generators as conjugations on the defining space -/

noncomputable section
namespace BMSZ.AC.ClassicalOrbit
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  [FiniteDimensional ℂ V]


open NormedSpace
open scoped Matrix.Norms.Operator

/-- A matrix exponential is needed only on the defining space. -/
theorem one_inner (x : matrixLie Q) (N : ℕ)
    (hn : (LieAlgebra.ad ℂ (matrixLie Q) x)^N = 0) :
    ∃ g : V ≃ₗ[ℂ] V, ∀ y : matrixLie Q,
      ((data Q).exponential (x,N) y).val = g.conj y.val := by
  let b := finBasis ℂ V
  let e := LinearMap.toMatrixAlgEquiv b
  let a := e x.val
  let u : (Module.End ℂ V)ˣ :=
    ⟨e.symm (exp a),e.symm (exp (-a)),by
      rw [← map_mul,← Matrix.exp_add_of_commute a (-a) (Commute.refl a).neg_right,
        add_neg_cancel,exp_zero,map_one],by
      rw [← map_mul,← Matrix.exp_add_of_commute (-a) a (Commute.refl a).neg_left,
        neg_add_cancel,exp_zero,map_one]⟩
  refine ⟨LinearMap.GeneralLinearGroup.toLinearEquiv u,fun y ↦ ?_⟩
  let L := e.toLinearMap.comp (matrixLie Q).subtype
  have ht (z : matrixLie Q) :
      L (LieAlgebra.ad ℂ (matrixLie Q) x z) = a * L z - L z * a := by
    change e (x.val * z.val - z.val * x.val) = e x.val * e z.val - e z.val * e x.val
    rw [map_sub,map_mul,map_mul]
  apply e.injective
  change e _ = e (e.symm (exp a) * y.val * e.symm (exp (-a)))
  rw [map_mul,map_mul,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
  exact exp_clip L a _ hn ht y

/-- The product order agrees with composition in the endomorphism ring. -/
theorem inner {f : Module.End ℂ (matrixLie Q)} (hf : (data Q).Inner f) :
    ∃ g : V ≃ₗ[ℂ] V, ∀ y : matrixLie Q, (f y).val = g.conj y.val := by
  obtain ⟨l,hl,rfl⟩ := hf
  induction l with
  | nil => exact ⟨LinearEquiv.refl ℂ V,fun y ↦ rfl⟩
  | cons p l ih =>
    obtain ⟨g,hg⟩ := one_inner (Q := Q) p.1 p.2 (hl p List.mem_cons_self)
    obtain ⟨h,hh⟩ := ih (fun a ha ↦ hl a (List.mem_cons_of_mem _ ha))
    refine ⟨h.trans g,fun y ↦ ?_⟩
    rw [List.map_cons,List.prod_cons]
    let t := (l.map (data Q).exponential).prod
    change ((data Q).exponential (p.1,p.2) (t y)).val = g.conj (h.conj y.val)
    exact (hg (t y)).trans (congrArg g.conj (hh y))

end BMSZ.AC.ClassicalOrbit
