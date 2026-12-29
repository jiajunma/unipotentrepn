import CombUnipotent.CountingProof.PositiveSpan
import CombUnipotent.CountingProof.CartanPaired
import CombUnipotent.Orbit.FlagDeterminant

/-! # The determinant of a centralizer in even orthogonal dimension

With no zero coordinate, the strictly positive eigenspace is a maximal
half-dimensional null subspace preserved by every intertwiner.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open scoped Classical

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem positive_half (b : Basis (Paired n 0) ℂ V) (z : Fin n → ℤ)
    (h : ∀ i, z i ≠ 0) :
    2 * finrank ℂ (Submodule.span ℂ (b '' {i | 0 < pairedWeight z i})) = finrank ℂ V := by
  let p := fun i : Paired n 0 ↦ 0 < pairedWeight z i
  have hn (i : Paired n 0) : pairedWeight z i ≠ 0 := by
    rcases i with ((i|i)|i)
    · exact h i
    · exact neg_ne_zero.mpr (h i)
    · exact Fin.elim0 i
  let e : Equiv.Perm (Paired n 0) := ⟨partner, partner, partner_involutive, partner_involutive⟩
  have hp (i) : p i ↔ ¬p (e i) := by
    change 0 < pairedWeight z i ↔ ¬0 < pairedWeight z (partner i)
    rw [pairedWeight_partner]
    have := hn i
    omega
  have hc := Fintype.card_congr (e.subtypeEquiv (p := p) (q := fun i ↦ ¬p i) hp)
  rw [Fintype.card_subtype_compl] at hc
  have hi : LinearIndependent ℂ (fun i : {i // p i} ↦ b i.val) :=
    b.linearIndependent.comp _ Subtype.val_injective
  have hs : b '' {i | 0 < pairedWeight z i} = Set.range (fun i : {i // p i} ↦ b i.val) := by
    ext u
    exact ⟨fun ⟨i, hi, e⟩ ↦ ⟨⟨i, hi⟩, e⟩, fun ⟨i, e⟩ ↦ ⟨i.val, i.prop, e⟩⟩
  rw [hs, finrank_span_eq_card hi, finrank_eq_card_basis b]
  omega

theorem positive_null (C : BMSZ.ClassicalSpace V) (b : Basis (Paired n 0) ℂ V)
    (hg : ∀ i j, C.B (b i) (b j) = standardGram 1 i j) (z : Fin n → ℤ) :
    C.Null (Submodule.span ℂ (b '' {i | 0 < pairedWeight z i})) := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, hi, rfl⟩ := h
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ k =>
      obtain ⟨j, hj, rfl⟩ := k
      have hn : partner i ≠ j := by
        rintro rfl
        change 0 < pairedWeight z (partner i) at hj
        change 0 < pairedWeight z i at hi
        rw [pairedWeight_partner] at hj
        omega
      rw [hg, standardGram, ite_eq_right hn]
    | zero => simp
    | add _ _ _ _ h k => rw [map_add, h, k, add_zero]
    | smul a _ _ h => rw [map_smul, h, smul_zero]
  | zero => intros; simp
  | add _ _ _ _ h k =>
    intro v hv
    rw [map_add, LinearMap.add_apply, h v hv, k v hv, add_zero]
  | smul a _ _ h =>
    intro v hv
    rw [map_smul, LinearMap.smul_apply, h v hv, smul_zero]

theorem centralizer_det (C : BMSZ.ClassicalSpace V) (H : Module.End ℂ V)
    (b : Basis (Paired n 0) ℂ V) (z : Fin n → ℤ) (h : ∀ i, z i ≠ 0)
    (hg : ∀ i j, C.B (b i) (b j) = standardGram 1 i j)
    (hb : ∀ i, H (b i) = (pairedWeight z i : ℂ) • b i)
    (e : V ≃ₗ[ℂ] V) (he : e ∈ C.isometryGroup) (hm : ∀ u, H (e u) = e (H u)) :
    LinearMap.det e.toLinearMap = 1 := by
  apply (positive_null C b hg z).det_stabilizer (positive_half b z h) he
  intro u hu
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    apply positive_span H b (pairedWeight z) hb _ _ hi
    rw [hm, hb, map_smul]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul t _ _ h => rw [map_smul]; exact Submodule.smul_mem _ t h

end BMSZ.Counting.DualGroup
