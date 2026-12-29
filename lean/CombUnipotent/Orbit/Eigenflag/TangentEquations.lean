import CombUnipotent.Orbit.Eigenflag.FramedMinors

/-! # Linearizing the full incidence in independent frames -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {w : P →ₗ[ℂ] V ⧸ P}

/-- Direct linearization at the top flag. The lifts F and G
move P and its perpendicular, respectively. The minors are
imposed with the source ranks, even when the source is empty. -/
def tangent_equations (C : ClassicalSpace V) (T : Module.End ℂ V) (P : Submodule ℂ V)
    (xs : DualPart) (A : Module.End ℂ V) (a : ℂ) (w : P →ₗ[ℂ] V ⧸ P) : Prop :=
  A ∈ C.g ∧ ∃ F G : Module.End ℂ V, w = plane_velocity P F ∧
    (∀ u ∈ P, ∀ v ∈ P, C.B (F u) v + C.B u (F v) = 0) ∧
    (∀ u ∈ P, ∀ z ∈ C.B.orthogonal P, C.B (F u) z + C.B u (G z) = 0) ∧
    (∀ u ∈ P, A u + T (F u) = a • u) ∧
    ∀ i, minor_equations (middle_map C P (T^i))
      (middle_map C P (power_variation T A i + T^i*G - F*T^i)) (ranks xs i)

/-- Comparison with the moving isometric frame. The proof
also establishes independence of the lifts in the two frames. -/
theorem tangent_equations_iff (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (ht : T ∈ C.g) (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P) :
    tangent_equations C T P xs A a w ↔ incidence_velocity C T P A a w := by
  have hx := (single_pair_exact hp ht (top_columns hp hk h₂ hc)).mp hP
  have he (D : Module.End ℂ V) (u : V) (hu : u ∈ P) : (A - ⁅D,T⁆) u = A u + T (D u) := by
    rw [Ring.lie_def,LinearMap.sub_apply,LinearMap.sub_apply,mul_apply_eq_comp,
      mul_apply_eq_comp,mem_ker.mp (hP.2.2.1 hu),map_zero,zero_sub,sub_neg_eq_add]
  constructor
  · rintro ⟨ha,F,G,rfl,hi,hg,hf,hm⟩
    obtain ⟨D,hd,heq⟩ := skew_frame C P (F.domRestrict P) (fun u v ↦ hi _ u.prop _ v.prop)
    have hr : ∀ u ∈ P, D u = F u := fun u hu ↦ heq ⟨u,hu⟩
    refine ⟨D,hd,?_,C.g.sub_mem ha (C.lie_mem_g hd ht),?_,?_⟩
    · ext u
      exact congrArg P.mkQ (hr _ u.prop).symm
    · intro u hu
      rw [he D u hu,hr _ hu,hf _ hu]
    · intro i
      rw [← framed_minors hd hr hg,hx.residual]
      exact hm i
  · rintro ⟨D,hd,rfl,ha,hf,hm⟩
    have hg : ∀ u ∈ P, ∀ z ∈ C.B.orthogonal P, C.B (D u) z + C.B u (D z) = 0 :=
      fun u _ z _ ↦ hd u z
    refine ⟨?_,D,D,rfl,fun u _ v _ ↦ hd u v,hg,?_,?_⟩
    · simpa only [sub_add_cancel] using C.g.add_mem ha (C.lie_mem_g hd ht)
    · intro u hu
      rw [← he D u hu,hf u hu]
    · intro i
      rw [← hx.residual,framed_minors hd (fun _ _ ↦ rfl) hg]
      exact hm i

end BMSZ.Orbit.Eigenflag
