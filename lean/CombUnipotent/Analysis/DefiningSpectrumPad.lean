import CombUnipotent.Analysis.DefiningSpectrumSlots
import Mathlib.Data.Fin.Tuple.Sort

/-! # Padding zero coordinates and sorting the Cartan parameters -/

noncomputable section
namespace BMSZ.Analysis.Weights

open Real

variable {n m c z : ℕ} {d : Fin n → ℝ}

def Spectrum.permute {t : Coord m} (s : Spectrum c z t d) (p : Equiv.Perm (Fin m)) :
    Spectrum c z (t ∘ p) d where
  enum := s.enum.trans (Equiv.sumCongr
    (Equiv.prodCongr p.symm (Equiv.refl _)) (Equiv.refl _))
  value i := by
    rw [s.value,Equiv.trans_apply]
    rcases s.enum i with ⟨k,j,b⟩|l <;> simp [axis]

/-- Extra zero parameters and structural zero weights both use indices of
the eigenvalue 1. -/
theorem Slots.pad (S : Slots c d) (hsize : S.size ≤ m) (hn : n = 2*c*m + z) :
    ∃ t : Coord m, (∀ i, 0 ≤ t i) ∧ Nonempty (Spectrum c z t d) := by
  classical
  let J := Fin S.size × Fin c × Bool
  let Z := Axes (m-S.size) c z
  let e : Fin m ≃ Fin S.size ⊕ Fin (m-S.size) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_sum]; omega)
  let X : Axes m c z ≃ J ⊕ Z :=
    (Equiv.sumCongr ((Equiv.prodCongr e (Equiv.refl _)).trans
      (Equiv.sumProdDistrib _ _ _)) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)
  let T := Set.range S.slot
  let e₁ : J ≃ T := Equiv.ofInjective S.slot S.slot.injective
  let e₂ : Z ≃ (Tᶜ : Set (Fin n)) := Fintype.equivOfCardEq (by
    have he : Fintype.card (Axes m c z) = Fintype.card (Fin n) := by
      rw [axes_card, Fintype.card_fin, hn]
    rw [Fintype.card_congr X, ← Fintype.card_congr (Equiv.Set.sumCompl T)] at he
    simpa only [Fintype.card_sum,Fintype.card_congr e₁,Nat.add_left_cancel_iff] using he)
  let Y : J ⊕ Z ≃ Fin n := (Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl T)
  let t : Coord m := fun i ↦ Sum.elim S.t (fun _ ↦ 0) (e i)
  have ht (i) : 0 ≤ t i := by
    unfold t
    rcases e i with k|k
    · exact (S.pos k).le
    · exact le_rfl
  have hY (k : Z) : d (Y (.inr k)) = 1 := S.leftover _ (e₂ k).property
  have hX (x : Axes m c z) : d (Y (X x)) = exp (axis t x) := by
    rcases x with ⟨i,j,b⟩|k
    · rcases he : e i with k|k
      · have hx : X (.inl (i,j,b)) = .inl (k,j,b) := by simp [X,he]; rfl
        rw [hx, axis, show t i = S.t k by simp [t,he]]
        exact S.value k j b
      · have hx : X (.inl (i,j,b)) = .inr (.inl (k,j,b)) := by simp [X,he]; rfl
        rw [hx,hY,axis,show t i = 0 by simp [t,he]]
        simp [pm]
    · rw [show X (.inr k) = .inr (.inr k) from rfl,hY,axis,exp_zero]
  refine ⟨t,ht,⟨(X.trans Y).symm, fun i ↦ ?_⟩⟩
  have he := hX ((X.trans Y).symm i)
  rw [← Equiv.trans_apply, (X.trans Y).apply_symm_apply] at he
  exact he

theorem Slots.ordered (S : Slots c d) (hsize : S.size ≤ m) (hn : n = 2*c*m + z) :
    ∃ t : Coord m, Antitone t ∧ (∀ i, 0 ≤ t i) ∧ Nonempty (Spectrum c z t d) := by
  obtain ⟨t,ht,⟨s⟩⟩ := S.pad hsize hn
  exact ⟨t ∘ Tuple.sortDesc t, Tuple.antitone_sortDesc t, fun i ↦ ht _,
    ⟨s.permute (Tuple.sortDesc t)⟩⟩

end BMSZ.Analysis.Weights
