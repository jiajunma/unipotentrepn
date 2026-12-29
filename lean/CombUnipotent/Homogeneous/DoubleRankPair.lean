import CombUnipotent.Homogeneous.DoubleRankCoordinate

/-! # The two determinant tests for a fixed doubled label -/

noncomputable section
namespace BMSZ.Homogeneous
open BMSZ.Orbit SYD
open scoped Classical

variable {xs : DualPart} {F E Z : SYD} {b : Analysis.Kind} {a p q : Signs}

variable (h : Situation b xs E) (hn : 2 ≤ xs.sum)
  (ht : Typed b.dual Z) (hz : HasShape Z (doubledOrbit b xs (cols E).sum))
  (hq : sig Z = q)

include h in
theorem cm_grows (hc : b = .C ∨ b = .M) (he : (cols E).sum = xs.tail.sum) :
    base E + eqPair ((first xs - second xs) / 2) = eqPair (xs.sum / 2) ∧
      (eqPair (xs.sum / 2)).1 + (eqPair (xs.sum / 2)).2 = xs.sum := by
  have h' : base E + eqPair ((first xs - second xs) / 2) = eqPair (xs.sum / 2) := by
    rcases hc with rfl|rfl
    · exact ((Situation.cm_base (γ := .C) h rfl).resolve_right
        (fun k ↦ by have := k.1; omega)).2
    exact ((Situation.cm_base (γ := .M) h rfl).resolve_right
      (fun k ↦ by have := k.1; omega)).2
  refine ⟨h',?_⟩
  have hp := h.parity (by rcases hc with rfl|rfl <;> rfl)
  have ht := second_le_first h.part.sorted
  have hu := h.rows_eq
  have hv := base_total E
  have := sum_split xs
  rw [← h',Prod.fst_add,Prod.snd_add]
  dsimp [eqPair]
  omega

theorem second_label_unique {F' : SYD} (h : Descends Z F) (h' : Descends Z F')
    (hs : sig F = sig F') : point F = point F' := by
  obtain ⟨Y,hy,he⟩ := h
  obtain ⟨Y',hy',he'⟩ := h'
  rw [hs] at hy
  obtain rfl := Option.some.inj (hy.symm.trans hy')
  exact he.symm.trans he'

include h hn ht hz hq in
theorem paired_cut_coordinate (ho : b = .C ∨ b = .M) (he : (cols E).sum ≠ xs.tail.sum) :
    signedSplit E (finishBD q) (point Z) =
      rankUnit (through b xs E (eqPair (xs.sum / 2)) Z) := by
  rw [through_cuts h he ho]
  refine split_coordinate _ _ ?_ ?_
  · intro a ha hu
    obtain ⟨hf,hc⟩ := cm_cut h ho he ha hu
    exact finish_coordinate h hn ht hz hq ho hf hc
  intro a a' ha hu ha' hu' h₁ h₂
  obtain ⟨hf,hc⟩ := cm_cut h ho he ha hu
  obtain ⟨hf',hc'⟩ := cm_cut h ho he ha' hu'
  exact remove_recover ha ha' (second_label_unique h₁ h₂
    ((balanced_signature ho hf h.part hc).trans (balanced_signature ho hf' h.part hc').symm))

include h hn ht hz hq in
theorem paired_naive_coordinate (ho : b = .C ∨ b = .M)
    (he : (cols E).sum = xs.tail.sum) :
    finishBD q (eqPair ((first xs - second xs) / 2) :: E) (point Z) =
      rankUnit (through b xs E (eqPair (xs.sum / 2)) Z) := by
  obtain ⟨hs,hp⟩ := cm_grows h ho he
  have ha : RowOK b (eqPair ((first xs - second xs) / 2)) := by
    rcases ho with rfl|rfl <;> rfl
  rw [through_grows_eq h he hp ha hs]
  exact finish_coordinate h hn ht hz hq ho ⟨ha,h.typed⟩ (h.grow_shape (by omega) hp hs)

end BMSZ.Homogeneous
