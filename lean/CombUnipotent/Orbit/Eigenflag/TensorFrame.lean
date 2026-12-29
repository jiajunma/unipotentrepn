import CombUnipotent.Orbit.Eigenflag.BracketSection

/-! # Linear inversion on the normalized tensor slice -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {L : Fin k → Dual ℂ V} {v : Fin k → V}
  {p : Brackets V k} {Q : Submodule ℂ V}
  {r : (V ⧸ P) →ₗ[ℂ] V} {w : P →ₗ[ℂ] V ⧸ P}

/-- The frame operator of the bracket columns is linear in the
tensor, with no normalization factor on the affine slice. -/
def tensor_frame (L : Fin k → Dual ℂ V) : Brackets V k →ₗ[ℂ] Module.End ℂ V where
  toFun p := frame_operator L (fun j ↦ bracket_column L j p)
  map_add' p q := by
    ext x
    simp only [LinearMap.add_apply,frame_operator_apply,map_add,smul_add,Finset.sum_add_distrib]
  map_smul' a p := by
    ext x
    simp only [RingHom.id_apply,LinearMap.smul_apply,frame_operator_apply,map_smul,
      Finset.smul_sum,smul_comm a]

/-- Recover the graph coordinate by quotienting the reconstructed
operator on the original plane. -/
def tensor_coordinate (P : Submodule ℂ V) (L : Fin k → Dual ℂ V) :
    Brackets V k →ₗ[ℂ] (P →ₗ[ℂ] V ⧸ P) where
  toFun p := P.mkQ ∘ₗ tensor_frame L p ∘ₗ P.subtype
  map_add' p q := by ext; simp
  map_smul' a p := by ext; simp

theorem tensor_frame_eq (he : p L = 1) :
    tensor_frame L p = frame_operator L (normalized_columns L p) := by
  have hf : normalized_columns L p = fun j ↦ bracket_column L j p := by
    funext j
    rw [normalized_columns,he,inv_one,one_smul]
  rw [hf]
  rfl

theorem tensor_frame_test (he : p L = 1) (x : V) (i : Fin k) :
    L i (tensor_frame L p x) = L i x := by
  rw [tensor_frame_eq he]
  exact frame_test (normalized_test (show p L ≠ 0 from he ▸ one_ne_zero)) x i

theorem tensor_frame_mem (hp : plane_line Q p) (he : p L = 1) (x : V) :
    tensor_frame L p x ∈ Q := by
  have hn : p L ≠ 0 := he ▸ one_ne_zero
  rw [tensor_frame_eq he,← hp.recover hn]
  exact frame_operator_mem _ _ _

end BMSZ.Orbit.Eigenflag
