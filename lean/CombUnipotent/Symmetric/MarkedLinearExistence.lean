import CombUnipotent.Symmetric.MarkedLinearModel

/-! # The dimension and pairing criterion for adapted linear bases -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Orbit

variable {n : ℕ} {q : Bool} {x : Marked n} {V W : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem LinearFrame.map {X : LinearData q V} {Y : LinearData q W} {B : Basis (Fin n) ℂ V}
    (h : x.LinearFrame X B) {e : V ≃ₗ[ℂ] W} (he : Intertwines X.J Y.J e.toLinearMap) :
    x.LinearFrame Y (B.map e) := by
  intro i
  obtain ⟨a, ha⟩ := h i
  refine ⟨a, ?_⟩
  rw [Basis.map_apply, Basis.map_apply]
  have hh : Y.J (e (B i)) = e (X.J (B i)) := he _
  rw [hh, ha, map_smul]

theorem frame_rank (B : Basis (Fin n) ℂ V) : finrank ℂ V = n :=
  (finrank_eq_card_basis B).trans (Fintype.card_fin n)

theorem linear_frame_iff [FiniteDimensional ℂ V] (x : Marked n) (X : LinearData q V) :
    (∃ B : Basis (Fin n) ℂ V, x.LinearFrame X B) ↔
      finrank ℂ V = n ∧ (q = true → x.perfect) := by
  constructor
  · rintro ⟨B, h⟩
    refine ⟨frame_rank B, ?_⟩
    rintro rfl
    exact h.perfect
  · rintro ⟨hd, hp⟩
    obtain ⟨e, he⟩ := (x.partnerJ_square q hp).equiv X.square (by simp [hd])
    exact ⟨_, (x.model_frame q hp).map (Y := X) (e := e) he⟩

end BMSZ.Counting.Symmetric.Marked
