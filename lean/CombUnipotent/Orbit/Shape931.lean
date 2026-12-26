import CombUnipotent.Orbit.Inverse931
import CombUnipotent.Orbit.LiftTerms

/-! # The corrected augmentation for every signed diagram over the descended orbit -/

noncomputable section

namespace BMSZ.Orbit.SYD.Augmentation
open BMSZ.Analysis (Kind)

variable {s : Kind} {E F : SYD} {z a : Signs} {d k : ℕ}

variable {xs : DualPart}

theorem typed (hs : oddFree s) (ht : Typed s.dual E)
    (h : run s z k d E = some F) : Typed s F := by
  obtain ⟨_,a,ha,_,rfl⟩ := run_iff.mp h
  have he : RowOK s.dual (eqPair k) := by simp [RowOK,hs,eqPair]
  exact ⟨ha,ht.head.sub he,ht.tail⟩

theorem shape (hs : xs.SortedGE) (hn : z.1+z.2 = xs.sum)
    (hz : HasShape E (DualPart.addFirst (2*k) xs.tail))
    (h : run s z k (2*k) E = some F) : HasShape F xs := by
  have he := hz.size (addFirst_sorted hs.pairwise.tail.sortedGE _)
  rw [DualPart.sum_addFirst] at he
  have hr : first (cols E) = first (DualPart.addFirst (2*k) xs.tail) := hz 0
  rw [first_cols,first_addFirst,first_tail] at hr
  obtain ⟨hc,a,_,ha,rfl⟩ := run_iff.mp h
  have hc' := remove_rows hc
  have ht := base_total E
  have ht' := sum_split xs
  intro i
  match i with
  | 0 =>
    change rows (a :: remove E (eqPair k)) = first xs
    rw [rows]
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,eqPair] at ha hc' ⊢
    omega
  | 1 =>
    change rows (remove E (eqPair k)) = second xs
    simp only [eqPair] at hc' ⊢
    omega
  | i+2 =>
    have hh := hz (i+1)
    rw [get_tail,get_tail (DualPart.addFirst _ _),tail_addFirst,tail_cols] at hh
    rw [get_tail xs,get_tail xs.tail]
    exact hh

theorem term (hs : oddFree s) (ht : Typed s.dual E) (hp : xs.SortedGE)
    (hn : z.1+z.2 = xs.sum) (hz : HasShape E (DualPart.addFirst (2*k) xs.tail))
    (h : run s z k (2*k) E = some F) :
    Typed s F ∧ sig F = z ∧ HasShape F xs ∧
      ∃ D, descend? F (sig E) = some D ∧ point D = point E :=
  ⟨typed hs ht h,(target_iff h).mpr rfl,shape hp hn hz h,back h⟩

end BMSZ.Orbit.SYD.Augmentation
