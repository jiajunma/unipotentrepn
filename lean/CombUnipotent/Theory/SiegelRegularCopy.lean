import CombUnipotent.Theory.SiegelRegularOrbit

/-! # A two-sided submodule containing a copy contains its coefficients -/

noncomputable section

namespace BMSZ.Theory.SiegelRegular
open Module
open scoped Classical

variable {H : Type} [Group H]
  {U V W : Submodule ℂ (H → ℂ)}

structure Copy (U V : Submodule ℂ (H → ℂ)) where
  f : U →ₗ[ℂ] (H → ℂ)
  maps : ∀ v, f v ∈ V
  faithful : Function.Injective f
  equivariant : ∀ g (v w : U), w.val = left g v.val → f w = left g (f v)

namespace Copy
variable (e : Copy U V)

def eval (a : H) : Dual ℂ U := (LinearMap.proj a).comp e.f

theorem dual (h : FiniteDimensional ℂ U) :
    Submodule.span ℂ (Set.range e.eval) = ⊤ := by
  let D := Submodule.span ℂ (Set.range e.eval)
  let t : U →ₗ[ℂ] Dual ℂ D := D.dualRestrict.comp (Dual.eval ℂ U)
  have ht : Function.Injective t := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v he
    apply e.faithful
    rw [map_zero]
    ext a
    exact DFunLike.congr_fun he ⟨e.eval a,Submodule.subset_span (Set.mem_range_self _)⟩
  have hr := LinearMap.finrank_le_finrank_of_injective ht
  rw [Subspace.dual_finrank_eq] at hr
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [Subspace.dual_finrank_eq]
  exact hr

include e in
theorem coefficients (h : Simple U) (k : Both V) : orbit U ≤ V := by
  apply generates _ k
  intro v hv
  let c : Dual ℂ U →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun φ g ↦ φ (h.stable.act g ⟨v,hv⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have he : Submodule.span ℂ (Set.range e.eval) ≤ V.comap c := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change c (e.eval a) ∈ V
    have ht : c (e.eval a) = right a (e.f ⟨v,hv⟩) := by
      ext g
      exact congrFun (e.equivariant g ⟨v,hv⟩ (h.stable.act g ⟨v,hv⟩) rfl) a
    rw [ht]
    exact k.2 _ _ (e.maps _)
  rw [e.dual h.finite] at he
  let l : Dual ℂ U := (LinearMap.proj 1).comp U.subtype
  have hl : c l = v := by
    ext g
    change v (g*1) = v g
    rw [mul_one]
  rw [← hl]
  exact he (show l ∈ ⊤ from Submodule.mem_top)

end Copy

end BMSZ.Theory.SiegelRegular
