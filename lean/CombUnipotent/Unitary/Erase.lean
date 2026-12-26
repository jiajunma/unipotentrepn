import CombUnipotent.Unitary.Many

/-! # Every signed target with two columns of height k has exactly one parent -/

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Finset

variable {k : ℕ} {E F G : SYD} {a b c : Signs} {bs : DualPart}

theorem height_bound (h : k ∈ cols F) : k ≤ rows F := by
  cases F with
  | nil => simp [cols] at h
  | cons a F =>
    rcases List.mem_cons.mp h with he|ht
    · exact he.le
    exact (List.pairwise_cons.mp (sorted (a :: F)).pairwise).1 k ht

theorem at_front (h : 2 ≤ (cols F).count k) (hle : rows F ≤ k) :
    ∃ a G, F = (0,0) :: a :: G ∧ a.1+a.2 + rows G = k := by
  have hr := height_bound (List.count_pos_iff.mp (show 0 < (cols F).count k by omega))
  cases F with
  | nil => simp [cols] at h
  | cons b F =>
    have hh : rows (b :: F) = k := le_antisymm hle hr
    rw [cols,List.count_cons,hh] at h
    have hk := height_bound (List.count_pos_iff.mp (show 0 < (cols F).count k by
      simp only [beq_self_eq_true,ite_true] at h; omega))
    change b.1 + b.2 + rows F = k at hh
    have hb : b = (0,0) := by ext <;> dsimp <;> omega
    cases F with
    | nil => simp [cols] at h
    | cons a G =>
      refine ⟨a,G,by rw [hb],?_⟩
      change rows (a :: G) = k
      omega

theorem has_source (h : 2 ≤ (cols F).count k) : ∃ E, Extends k E F := by
  induction F with
  | nil => simp [cols] at h
  | cons a F ih =>
    by_cases hh : rows (a :: F) ≤ k
    · obtain ⟨b,G,he,hb⟩ := at_front h hh
      exact ⟨G,he.symm ▸ Extends.new G b hb⟩
    have hr : 2 ≤ (cols F).count k := by
      simpa [cols,List.count_cons,ne_of_gt (lt_of_not_ge hh)] using h
    by_cases ht : rows F ≤ k
    · obtain ⟨c,G,rfl,hc⟩ := at_front hr ht
      exact ⟨_,Extends.split G a c (by simp only [rows] at hh; omega) hc⟩
    obtain ⟨G,hG⟩ := ih hr
    have := hG.height
    exact ⟨_,.strip a (by omega) hG⟩

variable {xs : DualPart}

theorem single_inverse (hs : xs.SortedGE) (he : F.cols = glRaw xs [k]) :
    Extends k (erase k F) F ∧ cols (erase k F) = xs := by
  have hp := glRaw_step xs k []
  rw [glRaw_nil hs,← he] at hp
  obtain ⟨E,hE⟩ := has_source (F := F) (k := k) (by
    rw [hp.count_eq k]
    simp)
  rw [hE.recover]
  refine ⟨hE, List.Perm.eq_of_pairwise' E.sorted.pairwise hs.pairwise ?_⟩
  have h := hE.perm.symm.trans hp
  exact List.Perm.cons_inv (List.Perm.cons_inv h)

theorem inverse (hs : xs.SortedGE) (he : F.cols = glRaw xs bs) :
    F ∈ support (recover F bs) bs ∧ cols (recover F bs) = xs := by
  induction bs generalizing F with
  | nil =>
    rw [glRaw_nil hs] at he
    exact ⟨mem_singleton_self _,he⟩
  | cons k bs ih =>
    rw [Levi.raw_step] at he
    obtain ⟨ht,hh⟩ := single_inverse (glRaw_sorted _ _) he
    obtain ⟨hm,hc⟩ := ih hh
    exact ⟨support_step.mpr ⟨_,hm,ht⟩,hc⟩

theorem fibre (h : F.cols = glRaw E.cols bs) :
    F ∈ support E bs ↔ recover F bs = E :=
  ⟨erase_all, fun he ↦ by rw [← he]; exact (inverse E.sorted h).1⟩

end BMSZ.TypeA.Induction
