import CombUnipotent.Symmetric.MarkedCartanDiagonal
import CombUnipotent.Symmetric.MarkedDiagonal

/-! # The centralizer in a group acting on the standard complex space -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*} [Group G]

def centralizer (H : LieSubalgebra ℂ (End ℂ V)) (ρ : G →* V ≃ₗ[ℂ] V) : Subgroup G where
  carrier := {g | ∀ a ∈ H, Commute a (ρ g).toLinearMap}
  one_mem' := by
    intro a _
    rw [map_one]
    exact Commute.one_right a
  mul_mem' {g k} hg hk := by
    intro a ha
    rw [map_mul]
    exact (hg a ha).mul_right (hk a ha)
  inv_mem' {g} hg := by
    intro a ha
    rw [map_inv]
    apply LinearMap.ext
    intro v
    have he : a (ρ g ((ρ g).symm v)) = ρ g (a ((ρ g).symm v)) :=
      DFunLike.congr_fun (hg a ha).eq _
    rw [LinearEquiv.apply_symm_apply] at he
    exact (ρ g).eq_symm_apply.mpr he.symm

variable (B : Basis (Fin n) ℂ V) (ρ : G →* V ≃ₗ[ℂ] V)

theorem mem_centralizer (H : LieSubalgebra ℂ (End ℂ V)) (g : G) :
    g ∈ centralizer H ρ ↔ ∀ a ∈ H, Commute a (ρ g).toLinearMap := Iff.rfl

theorem mem_line_iff (g : G) :
    g ∈ Frame.lineGroup B ρ ↔ (ρ g).toLinearMap ∈ diagonalLie B := by
  rw [Frame.mem_lineGroup, mem_diagonal]
  exact forall_congr' fun i ↦ Submodule.mem_span_singleton.trans
    ⟨fun ⟨c, h⟩ ↦ ⟨c, h.symm⟩, fun ⟨c, h⟩ ↦ ⟨c, h.symm⟩⟩

theorem diag_mem (z : Fin n → ℂˣ) : (Frame.diag B z).toLinearMap ∈ diagonalLie B :=
  fun i ↦ ⟨_, Frame.diag_apply B z i⟩

theorem centralizer_diagonal : centralizer (diagonalLie B) ρ = Frame.lineGroup B ρ := by
  apply SetLike.ext
  intro g
  rw [mem_centralizer, mem_line_iff, mem_diagonal, ← commutes_iff]
  exact ⟨fun h b hb ↦ (h b hb).symm, fun h b hb ↦ (h b hb).symm⟩

theorem centralizer_basis [FiniteDimensional ℂ V] (H : LieSubalgebra ℂ (End ℂ V))
    [H.IsCartanSubalgebra] (hd : finrank ℂ V = n) :
    ∃ B : Basis (Fin n) ℂ V, H = diagonalLie B ∧ centralizer H ρ = Frame.lineGroup B ρ := by
  obtain ⟨B, he⟩ := cartan_basis_of_rank H hd
  exact ⟨B, he, he.symm ▸ centralizer_diagonal B ρ⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
