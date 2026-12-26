import CombUnipotent.Orbit.Augmentation931

/-! # Recovering every signed diagram directly from its geometric descent in (9.31) -/

noncomputable section

namespace BMSZ.Orbit.SYD.Augmentation
open BMSZ.Analysis (Kind)

variable {s : Kind} {E F : SYD} {z a : Signs} {d k : ℕ}

theorem remove_augment (c : Signs) (E : SYD) :
    point (remove (augment c E) c) = point E := by
  rw [remove,hd_augment,tail_augment,SYD.add_sub]
  exact point_pad E

theorem base_congr (h : point E = point F) : base E = base F := by
  obtain ⟨hf,hs⟩ := fc_sig_congr h
  rw [base,base,hf,hs]

theorem cut_augment (hc : eqPair k ≤ hd E) :
    point (augment (eqPair k) (remove E (eqPair k))) = point E := by
  change point ((eqPair k + (hd E - eqPair k)) :: E.tail) = _
  rw [SYD.sub_add hc]
  exact point_pad _

theorem back (h : run s z k (2*k) E = some F) :
    ∃ D, descend? F (sig E) = some D ∧ point D = point E := by
  obtain ⟨hc,a,_,_,rfl⟩ := run_iff.mp h
  refine ⟨augment (eqPair k) (remove E (eqPair k)),?_,cut_augment hc⟩
  have he := remove_sig hc
  have hle := SYD.le_of_add he
  simp only [descend?,List.tail_cons,ite_eq_left hle,SYD.sub_of_add he]

theorem reconstruct (ht : Typed s F) (k : ℕ) (he : E = augment (eqPair k) F.tail) :
    ∃ D, run s (sig F) k (2*k) E = some D ∧ point D = point F := by
  have hc : eqPair k ≤ hd E := by rw [he,hd_augment]; exact SYD.le_add _ _
  have hf : point (remove E (eqPair k)) = point F.tail := by rw [he,remove_augment]
  refine ⟨hd F :: remove E (eqPair k),run_iff.mpr ⟨hc,hd F,ht.head,?_,rfl⟩,
    (point_cons hf _).trans (point_pad F)⟩
  rw [← cut_base hc,base_congr hf,← add_assoc,← sig_cons,(fc_sig_congr (point_pad F)).2]

theorem inverse {q : Signs} (ht : Typed s F) (hs : oddFree s) (hq : RowOK s.dual q)
    (h : descend? F q = some E) (hk : q.1 + q.2 = (cols F.tail).sum + 2*k) :
    ∃ D, run s (sig F) k (2*k) E = some D ∧ point D = point F := by
  have ho : oddFree s.dual = false := by rw [oddFree_dual,hs]; rfl
  have hbal := ht.tail.balanced ho
  have heq : q.1 = q.2 := by simpa [RowOK,ho] using hq
  have hn := sig_total F.tail
  unfold descend? at h
  split at h
  · next hl =>
    apply reconstruct ht
    rw [← Option.some.inj h]
    congr 1
    exact Prod.ext (by simp [eqPair]; omega) (by simp [eqPair]; omega)
  · contradiction

end BMSZ.Orbit.SYD.Augmentation
