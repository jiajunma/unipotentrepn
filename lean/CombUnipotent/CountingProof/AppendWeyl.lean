import CombUnipotent.CountingProof.AppendSum
import CombUnipotent.CountingProof.TransportSigns
import CombUnipotent.CountingProof.TransportWeyl

/-! # The Weyl orbit and the positive system in the ordered coordinates of (6.16)
-/

noncomputable section

namespace BMSZ.Counting.Roots
open Module

open SignedPerm Wreath
open scoped Classical

variable {m n : ℕ} {x u : Fin m → ℤ} {y v : Fin n → ℤ} {t : Dynkin}

theorem append_conjugate (h : Conjugate t (Sum.elim x y) (Sum.elim u v)) :
    Conjugate t (Fin.append x y) (Fin.append u v) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨_, rename_weyl finSumFinEquiv t g hg,
    rename_sends finSumFinEquiv g (append_at_sum x y) (append_at_sum u v) h⟩

theorem lex_of_fin_lt {i j : Fin m ⊕ Fin n} (h : finSumFinEquiv i < finSumFinEquiv j) :
    Sum.Lex (· < ·) (· < ·) i j := by
  rcases i with i|i <;> rcases j with j|j
  · exact .inl (show i.val < j.val from h)
  · exact .sep _ _
  · change m + i.val < j.val at h
    omega
  · change m + i.val < m + j.val at h
    exact .inr (Nat.lt_of_add_lt_add_left h)

theorem append_dominant (h : Dominant t (Sum.Lex (· < ·) (· < ·)) (Sum.elim x y)) :
    Dominant t (· < ·) (Fin.append x y) := by
  constructor
  · intro i j hij
    obtain ⟨a, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
    obtain ⟨b, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective j
    simpa only [append_at_sum] using h.diff (lex_of_fin_lt hij)
  · intro ht i j hij
    obtain ⟨a, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
    obtain ⟨b, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective j
    simpa only [append_at_sum] using h.add ht (lex_of_fin_lt hij)
  · intro ht i
    obtain ⟨a, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
    simpa only [append_at_sum] using h.single ht a

end BMSZ.Counting.Roots
