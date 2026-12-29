import CombUnipotent.CountingProof.SymplecticConnected
import CombUnipotent.CountingProof.HalfConnected
import CombUnipotent.CountingProof.CompactRotation
import CombUnipotent.CountingProof.CompactRestriction
import CombUnipotent.CountingProof.SymplecticAction

/-! # The metaplectic double cover in every rank

For positive rank a compact rotation connects both elements of the
central kernel. The real symplectic group is connected, so the total
space is connected. In rank zero the same formula gives exactly the
two central signs.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

open BMSZ.Counting.Standard

variable {n : ℕ}

theorem connected (hn : 0 < n) : ConnectedSpace (Mp n) := by
  let : ConnectedSpace (symp n) := symp_connected n
  let i : Fin n := ⟨0, hn⟩
  exact connected_of_sign (symp_closed n) (signPath i) (signPath_cont i)
    (signPath_zero i) (signPath_one i)

theorem zero_disconnected : ¬ConnectedSpace (Mp 0) := by
  intro h
  let : ConnectedSpace (Mp 0) := h
  have e : ({1} : Set (Mp 0))ᶜ = {centralSign (symp 0)} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨(rank_zero x).resolve_left, fun he hx ↦ sign_ne _ (he.symm.trans hx)⟩
  have hc : IsClopen ({1} : Set (Mp 0)) :=
    ⟨isClosed_singleton, isClosed_compl_iff.mp (by rw [e]; exact isClosed_singleton)⟩
  have hm : centralSign (symp 0) ∈ ({1} : Set (Mp 0)) := by
    rw [hc.eq_univ (Set.singleton_nonempty _)]
    trivial
  exact sign_ne _ hm

theorem connected_iff (n : ℕ) : ConnectedSpace (Mp n) ↔ 0 < n := by
  refine ⟨fun h ↦ Nat.pos_of_ne_zero ?_, connected⟩
  rintro rfl
  exact zero_disconnected h

theorem original_double_cover {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (Y : ClassicalData .M W) (h : Module.finrank ℂ W = 2*n) :
    ∃ e : V (balanced n) ≃ₗ[ℂ] W,
      (symplecticSpace n).Preserves Y e ∧ (original e).range = Y.group ∧
      (∀ x : Mp n, original e x = 1 ↔ x = 1 ∨ x = centralSign (symp n)) ∧
      centralSign (symp n) ≠ 1 ∧ IsCoveringMap (project (symp n)) ∧
      (ConnectedSpace (Mp n) ↔ 0 < n) := by
  obtain ⟨e, he⟩ := (symplectic_coordinates Y n).mpr h
  exact ⟨e, he, original_range he, original_kernel e, sign_ne _, symplectic_covering n,
    connected_iff n⟩

end BMSZ.Counting.Metaplectic
