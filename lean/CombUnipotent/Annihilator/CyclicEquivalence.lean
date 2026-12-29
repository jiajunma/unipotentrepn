import CombUnipotent.Annihilator.OrbitInput
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Isomorphism of cyclic modules with the same relations -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.PBW
open Wall Module

variable {A : Type} [Ring A] [Algebra ℂ A] {M N : Fibre A} {v : M.V} {w : N.V}

theorem generates (h : M.Simple) (hv : v ≠ 0) :
    ∀ x : M.V, ∃ u, M.d u v = x := by
  let U := LinearMap.range (onVector M v)
  have hs : ∀ u : A, ∀ x ∈ U, M.d u x ∈ U := by
    rintro u _ ⟨a,rfl⟩
    exact ⟨u*a,show M.d (u*a) v = M.d u (M.d a v) by rw [map_mul,mul_apply_eq_comp]⟩
  have hu : v ∈ U := ⟨1,show M.d 1 v = v by rw [map_one,one_apply_eq_self]⟩
  rcases h.2 U hs with hb|ht
  · exact (hv ((Submodule.mem_bot (R := ℂ) (M := M.V)).mp (hb.le hu))).elim
  exact fun x ↦ show x ∈ U from ht.ge Submodule.mem_top

theorem cyclic_equivalent (hv : ∀ x, ∃ u, M.d u v = x) (hw : ∀ x, ∃ u, N.d u w = x)
    (he : relations M v = relations N w) : Equivalent M N := by
  let f := onVector M v
  let g := onVector N w
  have h : LinearMap.ker f = LinearMap.ker g := by
    ext u
    exact SetLike.ext_iff.mp he u
  let i := f.quotKerEquivOfSurjective hv
  let j := g.quotKerEquivOfSurjective hw
  let e := (i.symm.trans (Submodule.quotEquivOfEq _ _ h)).trans j
  have he' (u : A) : e (M.d u v) = N.d u w := by
    change j ((Submodule.quotEquivOfEq _ _ h) (i.symm (f u))) = g u
    rw [show f u = i (Submodule.Quotient.mk u) from rfl,LinearEquiv.symm_apply_apply,
      Submodule.quotEquivOfEq_mk]
    rfl
  refine ⟨e,fun r x ↦ ?_⟩
  obtain ⟨a,rfl⟩ := hv x
  rw [he' a]
  simpa only [map_mul,mul_apply_eq_comp] using he' (r*a)

end BMSZ.Counting.Continuation.AV.PBW
