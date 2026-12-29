import CombUnipotent.Orbit.Eigenflag.PlaneSeparator
import CombUnipotent.Orbit.Eigenflag.GraphBase

/-! # A splitting along the common kernel of the tests -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {L : Fin k → Dual ℂ V} {v : Fin k → V}
  {p : Brackets V k} {Q : Submodule ℂ V}
  {r : (V ⧸ P) →ₗ[ℂ] V} {w : P →ₗ[ℂ] V ⧸ P}

omit [FiniteDimensional ℂ V] in
theorem frame_test (ht : ∀ i j, L i (v j) = if i = j then 1 else 0)
    (x : V) (i : Fin k) : L i (frame_operator L v x) = L i x := by
  rw [frame_operator_apply,map_sum]
  simp [map_smul,ht]

/-- Choose the common kernel of the tests as vertical subspace. -/
theorem separates_plane.section (hl : separates_plane P L)
    (hd : finrank ℂ P = k) :
    ∃ r : (V ⧸ P) →ₗ[ℂ] V, quotient_section P r ∧ ∀ i x, L i (r x) = 0 := by
  obtain ⟨v,ht,hv⟩ := hl.frame hd
  let H := LinearMap.id - frame_operator L v
  have hn : P ≤ ker H := by
    intro x hx
    exact mem_ker.mpr (sub_eq_zero.mpr (frame_operator_fixed ht (hv.symm ▸ hx)).symm)
  let r := P.liftQ H hn
  refine ⟨r,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := P.mkQ_surjective x
    change P.mkQ (y - frame_operator L v y) = P.mkQ y
    have hm : P.mkQ (frame_operator L v y) = 0 := by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact hv ▸ frame_operator_mem _ _ _
    rw [map_sub,hm,sub_zero]
  · intro i x
    obtain ⟨y,rfl⟩ := P.mkQ_surjective x
    change L i (y - frame_operator L v y) = 0
    rw [map_sub,frame_test ht,sub_self]

omit [FiniteDimensional ℂ V] in
theorem projection_test (h : quotient_section P r) (hr : ∀ i x, L i (r x) = 0)
    (x : V) (i : Fin k) : L i (base_projection h x) = L i x := by
  have he := congrArg (L i) (base_split h x)
  rwa [map_add,hr,add_zero] at he

end BMSZ.Orbit.Eigenflag
