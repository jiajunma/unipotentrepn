import CombUnipotent.Orbit.Eigenflag.PluckerReconstruction

/-! # When a bracket is nonzero on a given plane -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
  {P : Submodule ℂ V} {v : Fin k → V} {L : Fin k → Dual ℂ V}

variable [FiniteDimensional ℂ V] {p : Brackets V k}

/-- A row test is nonsingular precisely when it separates
vectors of the plane. -/
def separates_plane (P : Submodule ℂ V) (L : Fin k → Dual ℂ V) : Prop :=
  ∀ x ∈ P, (∀ i, L i x = 0) → x = 0

theorem separates_plane.frame (h : separates_plane P L) (he : finrank ℂ P = k) :
    ∃ w : Fin k → V, (∀ i j, L i (w j) = if i = j then 1 else 0) ∧
      Submodule.span ℂ (Set.range w) = P := by
  let F := (LinearMap.pi L).comp P.subtype
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    exact Subtype.ext (h x x.prop (fun i ↦ congrFun (LinearMap.mem_ker.mp hx) i))
  have hd : finrank ℂ P = finrank ℂ (Fin k → ℂ) := by simp [he]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  choose w hw using fun j : Fin k ↦ hs (Pi.single j 1)
  let v : Fin k → V := fun j ↦ w j
  have ht (i j : Fin k) : L i (v j) = if i = j then 1 else 0 :=
    (congrFun (hw j) i).trans (Pi.single_apply _ _ _)
  have hm : plucker v L = 1 := by
    rw [plucker_det,show (Matrix.of fun i j ↦ L i (v j)) = 1 from
      Matrix.ext fun i j ↦ (ht i j).trans Matrix.one_apply.symm,Matrix.det_one]
  have hl := plucker_independent (hm ▸ one_ne_zero : plucker v L ≠ 0)
  refine ⟨v,ht,Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (w j).prop
  · rw [finrank_span_eq_card hl,Fintype.card_fin,he]

theorem plane_line.nonzero_iff (h : plane_line P p) (hp : p ≠ 0) :
    p L ≠ 0 ↔ separates_plane P L := by
  constructor
  · intro he x hx hx'
    rw [← h.recover he] at hx
    have ht := frame_operator_fixed (normalized_test he) hx
    simpa only [frame_operator_apply,hx',zero_smul,Finset.sum_const_zero] using ht.symm
  · intro hs he
    obtain ⟨w,ht,hw⟩ := hs.frame h.1
    exact hp ((h.change ht hw).trans (by rw [he,zero_smul]))

end BMSZ.Orbit.Eigenflag
