import CombUnipotent.Orbit.Eigenflag.LiftedSpan

/-! # An infinitesimal conjugation from the lifted strings -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

open Jordan

variable {m n : ℕ} {H : ℕ → Submodule ℂ V}
  {f : ∀ n, H n →ₗ[ℂ] V × V} {U : Module.End ℂ (V × V)}

omit [FiniteDimensional ℂ V] in
theorem lifted_surjective (hh : ∀ i, Head T i (H i)) (ht : T^m = 0)
    (hl : ∀ n u, (f n u).1 = u) (hs : ∀ n u, (first_order T A^(n+1)) (f n u) = 0) :
    Function.Surjective (FormGraph.left (lifted_span (first_order T A) f m)) := by
  apply range_eq_top.mp
  apply Jordan.spans hh ht
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,lifted_stable hs _ x.prop⟩,rfl⟩
  · intro n hn x hx
    have hu : f n ⟨x,hx⟩ ∈ lifted_span (first_order T A) f m := by
      simpa only [pow_zero,one_apply_eq_self] using
        lifted_mem (U := first_order T A) (f := f) hn (Nat.zero_le _) ⟨x,hx⟩
    exact ⟨⟨_,hu⟩,hl n ⟨x,hx⟩⟩

/-- The graph projection is an isomorphism. Its second
coordinate solves the commutator equation globally. -/
theorem gl_velocity (hn : IsNilpotent T) (hv : rank_velocity T A) :
    ∃ D : Module.End ℂ V, A = D*T - T*D := by
  obtain ⟨m,hm⟩ := hn
  choose H hh using exists_head T
  choose f hl hs using fun n ↦ lift_head hv (hh n)
  let R := lifted_span (first_order T A) f m
  have hsur : Function.Surjective (FormGraph.left R) := lifted_surjective hh hm hl hs
  have he : finrank ℂ R = finrank ℂ V := le_antisymm (lifted_dimension hh hm _ _)
    (finrank_le_finrank_of_surjective hsur)
  let l := LinearEquiv.ofBijective (FormGraph.left R)
    ⟨(injective_iff_surjective_of_finrank_eq_finrank he).mpr hsur,hsur⟩
  let D := FormGraph.right R ∘ₗ l.symm.toLinearMap
  have hd (p : V × V) (hp : p ∈ R) : D p.1 = p.2 := by
    change FormGraph.right R (l.symm (l ⟨p,hp⟩)) = p.2
    rw [l.symm_apply_apply]
    rfl
  refine ⟨D,?_⟩
  ext x
  obtain ⟨p,rfl⟩ := l.surjective x
  have hx : D (T p.val.1) = A p.val.1 + T p.val.2 := hd _ (lifted_stable hs _ p.prop)
  change A p.val.1 = D (T p.val.1) - T (D p.val.1)
  rw [hx,hd _ p.prop,add_sub_cancel_right]

end BMSZ.Orbit.Eigenflag
