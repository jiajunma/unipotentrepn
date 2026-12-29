import CombUnipotent.Orbit.Eigenflag.FlagTensor

/-! # Specialization in the normalized bracket chart preserves both plane and tensor -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {p : Brackets V k} {L : Fin k → Dual ℂ V}
  {E : Type*} [AddCommGroup E] [Module ℂ E] {S : Set E}
  {σ : Type*} {e : E ≃ₗ[ℂ] (σ → ℂ)} {F : E → Brackets V k}
  {Y : E → C.g} {a : E → ℂ}

theorem specialize_bracket_plane (ht : T ∈ C.g) (hf : regular_vector e F)
    (hy : regular_vector e Y) (ha : regular_vector e a) (h₀ : F 0 L ≠ 0)
    (hs : meets_origin e S)
    (hi : ∀ y ∈ S, incidence C xs k (T + (Y y).val) (a y) (bracket_plane L (F y))) :
    incidence C xs k (T + (Y 0).val) (a 0) (bracket_plane L (F 0)) := by
  let w := fun y ↦ normalized_columns L (F y)
  let M := fun y ↦ frame_transport L (w 0) (w y)
  have hw : regular_vector e (fun y ↦ frame_operator L (w y)) :=
    regular_vector.frame (w := w) (hf.normalized h₀) L
  have hm : regular_vector e M := (regular_vector.const e _).add hw
  apply plane_specialization ht (bracket_dimension h₀) hm (frame_transport_self _ _) hy ha hs
  intro y hy'
  rw [show (bracket_plane L (F 0)).map (M y) = bracket_plane L (F y) from
    frame_transport_map (normalized_test h₀) _]
  exact hi y hy'

theorem specialize_plucker (hf : regular_vector e F) (h₀ : F 0 L ≠ 0) (hs : meets_origin e S)
    (he : ∀ y ∈ S, F y = F y L • plucker (normalized_columns L (F y))) :
    F 0 = F 0 L • plucker (normalized_columns L (F 0)) := by
  apply AlternatingMap.ext
  intro M
  have hm := regular_vector.plucker_det
    (w := fun y ↦ normalized_columns L (F y)) (hf.normalized h₀) M
  apply sub_eq_zero.mp
  exact (regular.sub (hf.bracket M) (regular.mul (hf.bracket L) hm)).origin_zero hs
    (fun y hy ↦ sub_eq_zero.mpr (DFunLike.congr_fun (he y hy) M))

end BMSZ.Orbit.Eigenflag
