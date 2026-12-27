import CombUnipotent.MYD.StarMarkErratum

/-! # The inverse signed descent relation in (4.20) and Lemma 9.2 -/

namespace BMSZ.Orbit.SYD
open BMSZ.Analysis
variable {E F : SYD} {a : Signs} {s : Kind} {xs : DualPart} {k : ℕ}

/-- The target F descends to E as a row function, so padding is immaterial. -/
def Descends (F E : SYD) : Prop :=
  ∃ G, descend? F (sig E) = some G ∧ point G = point E

/-- Removing a at length one from E gives the naive descent of F. -/
def CutTail (a : Signs) (E F : SYD) : Prop :=
  a ≤ hd E ∧ point F.tail = point (remove E a)

theorem CutTail.sign (h : CutTail a E F) : sig F.tail + a = sig E := by
  rw [(fc_sig_congr h.2).2,remove_sig h.1]

theorem CutTail.unique (h : CutTail a E F) : sig E - sig F.tail = a :=
  sub_of_add h.sign

theorem CutTail.descends (h : CutTail a E F) : Descends F E := by
  rw [Descends,descend?,ite_eq_left (le_of_add h.sign),h.unique]
  refine ⟨_,rfl,?_⟩
  have hh := point_head h.2
  have ht := point_tail h.2
  rw [remove,hd_cons] at hh
  rw [remove,List.tail_cons] at ht
  rw [← point_pad (augment a F.tail),hd_augment,tail_augment,hh,sub_add h.1]
  exact (point_cons ht _).trans (point_pad E)

theorem Descends.cut (h : Descends F E) : CutTail (sig E - sig F.tail) E F := by
  obtain ⟨G,hg,he⟩ := h
  unfold descend? at hg
  split at hg
  · cases Option.some.inj hg
    have hh := point_head he
    have ht := point_tail he
    rw [hd_augment] at hh
    rw [tail_augment] at ht
    refine ⟨le_of_add hh,?_⟩
    rw [remove,sub_of_add hh]
    exact (point_pad F.tail).symm.trans (point_cons ht _)
  · contradiction

theorem Descends.split (h : Descends F E) (hp : xs.SortedGE)
    (he : Typed s.dual E) (hf : Typed s F)
    (hs : HasShape E (DualPart.addFirst (2*k) xs.tail)) (ht : HasShape F xs) :
    let a := sig E - sig F.tail
    RowOK s.dual a ∧ a.1 + a.2 = 2*k := by
  refine ⟨RowOK.sub he.signature hf.tail.signature,?_⟩
  have hh : HasShape F.tail xs.tail := by
    intro i
    have hu := ht (i+1)
    rwa [get_tail,tail_cols,get_tail xs] at hu
  have h₁ := hs.size (addFirst_sorted hp.pairwise.tail.sortedGE _)
  rw [DualPart.sum_addFirst] at h₁
  have h₂ := hh.size hp.pairwise.tail.sortedGE
  have h₃ := sig_total E
  have h₄ := sig_total F.tail
  have h₅ := h.cut.sign
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add] at h₅
  omega

theorem Descends.cStar (h : Descends F E) (hp : xs.SortedGE)
    (he : Typed .Dstar E) (hf : Typed .Cstar F)
    (hs : HasShape E (DualPart.addFirst (2*k) xs.tail)) (ht : HasShape F xs) :
    CutTail (eqPair k) E F := by
  obtain ⟨ha,hh⟩ := h.split (s := .Cstar) hp he hf hs ht
  change (sig E - sig F.tail).1 = (sig E - sig F.tail).2 at ha
  rw [show eqPair k = sig E - sig F.tail by simp only [eqPair,Prod.ext_iff]; omega]
  exact h.cut

theorem Descends.dStar (h : Descends F E) (hp : xs.SortedGE)
    (he : Typed .Cstar E) (hf : Typed .Dstar F)
    (hs : HasShape E (DualPart.addFirst (2*k) xs.tail)) (ht : HasShape F xs) :
    ∃ j ≤ k, CutTail (MYD.Theta.dIndex k j) E F := by
  obtain ⟨ha,hh⟩ := h.split (s := .Dstar) hp he hf hs ht
  have hb : bothEven (sig E - sig F.tail) := ha rfl
  unfold bothEven at hb
  refine ⟨(sig E - sig F.tail).1 / 2,by omega,?_⟩
  rw [show MYD.Theta.dIndex k ((sig E - sig F.tail).1 / 2) = sig E - sig F.tail by
    simp only [MYD.Theta.dIndex,Prod.ext_iff]; omega]
  exact h.cut

end BMSZ.Orbit.SYD
