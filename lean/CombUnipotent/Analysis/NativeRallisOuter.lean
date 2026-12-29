import CombUnipotent.Analysis.NativeRallisRange

/-!
# Realizing the prescribed positive residual rank in JAMS 7.12

For a split triple no good orbit is among the hypotheses. Produce auxiliary
columns from its two dimensions alone. When the difference of dimensions is
zero in the symplectic case, a column of the balanced pair gets the extra box.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult RootDensity
open ActualMargins (Split half dim_parity)
open DualPart (PairParity)
open scoped Classical

private theorem rep_pair (m t : ℕ) (h : m % 2 = 0 ∨ t % 2 = 0) :
    PairParity (List.replicate m t) := by
  match m with
  | 0 => exact trivial
  | 1 => exact h.resolve_left (by decide)
  | n + 2 => exact ⟨rfl,rep_pair n t (by omega)⟩

private theorem cons_pair (b m t : ℕ) (he : b % 2 = t % 2)
    (h : m % 2 = 1 ∨ t % 2 = 0) : PairParity (b :: List.replicate m t) := by
  cases m with
  | zero => exact he.trans (h.resolve_left (by decide))
  | succ n => exact ⟨he,rep_pair n t (by omega)⟩

private theorem rep_head (m t : ℕ) : first (List.replicate m t) ≤ t := by
  cases m <;> simp [List.replicate_succ]

private theorem rep_sorted {b m t : ℕ} (h : t ≤ b) :
    (b :: List.replicate m t).SortedGE := by
  refine sorted_cons.mpr ⟨(rep_head m t).trans h,?_⟩
  intro i j _
  simp [List.getElem_replicate]

private theorem tail_ones {s : Kind} {k n : ℕ} (h : n + 1 < k)
    (hn : n % 2 = 0) (hs : s = .B ∨ s = .D) :
    ∃ xs : DualPart, xs.sum = k ∧ Good s xs n ∧ Partition (orthogonal s) xs := by
  have he : (List.replicate n 1).sum = n := by simp
  refine ⟨(k-n) :: List.replicate n 1,by rw [List.sum_cons,he]; omega,?_,
    rep_sorted (by omega),?_⟩
  · have := rep_head n 1
    refine ⟨.inl he.symm,?_⟩
    rcases hs with rfl|rfl <;> simp [quaternionic,orthogonal] <;> omega
  rcases hs with rfl|rfl <;> exact rep_pair _ _ (.inl hn)

private theorem tail_twos {s : Kind} {k n : ℕ}
    (hk : k % 2 = 0) (hn : n % 2 = 0) (h : n < k)
    (hs : s = .C ∨ s = .Cstar ∨ s = .Dstar) :
    ∃ xs : DualPart, xs.sum = k ∧ Good s xs n ∧ Partition (orthogonal s) xs := by
  have he : (List.replicate (n/2) 2).sum = n := by
    rw [List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
    omega
  refine ⟨(k-n) :: List.replicate (n/2) 2,by rw [List.sum_cons,he]; omega,?_,
    rep_sorted (by omega),?_⟩
  · refine ⟨.inl he.symm,?_⟩
    rcases hs with rfl|rfl|rfl <;> simp [quaternionic,orthogonal,he]
  rcases hs with rfl|rfl|rfl
  · exact cons_pair _ _ _ (by omega) (.inr rfl)
  · exact cons_pair _ _ _ (by omega) (.inr rfl)
  exact rep_pair _ _ (.inr rfl)

private theorem odd_tail {k n : ℕ} (hk : k % 2 = 0) (hn : n % 2 = 1) (h : n < k) :
    ∃ xs : DualPart, xs.sum = k ∧ Good .M xs n ∧ Partition false xs := by
  have he : (List.replicate n 1).sum = n := by simp
  exact ⟨(k-n) :: List.replicate n 1,by rw [List.sum_cons,he]; omega,
    ⟨.inl he.symm,by simp [quaternionic,orthogonal,he]⟩,rep_sorted (by omega),
    cons_pair _ _ _ (by omega) (.inl hn)⟩

private theorem balanced {k : ℕ} (hk : k % 2 = 0) (h : 2 ≤ k) :
    ∃ xs : DualPart, xs.sum = k ∧ Good .C xs k ∧ Partition false xs := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  refine ⟨List.replicate (m+2) 1,by simp,?_,rep_sorted le_rfl,rep_pair _ _ (.inl hk)⟩
  refine ⟨.inr ⟨?_,rfl⟩,?_⟩ <;> simp [List.replicate_succ,orthogonal,quaternionic] <;> omega

variable {s : Kind} {k n κ : ℕ} {q : Signs}

theorem compatible (a : Allowed s k) (hn : n % 2 = if s.dual = .B then 1 else 0)
    (hκ : 0 < κ) (he : n + κ = splitRank s k) :
    ∃ xs : DualPart, xs.sum = k ∧ Good s xs n ∧ Partition (orthogonal s) xs := by
  have hk := a.parity
  cases s <;> simp only [Kind.dual,splitRank,reduceCtorEq,ite_true,ite_false] at he hn hk
  · exact tail_ones (by omega) hn (by simp)
  · by_cases h : n = k
    · subst n
      exact balanced hk a.size
    exact tail_twos hk hn (by omega) (by simp)
  · exact tail_ones (by omega) hn (by simp)
  · exact odd_tail hk hn (by omega)
  · exact tail_twos hk hn (by omega) (by simp)
  · exact tail_twos hk hn (by omega) (by simp)

variable {t u v : Signature}

theorem rank_eq (h : Split t u v κ) : kappa t.kind t.dim u.dim = κ := by
  have ha := h.ambient
  cases he : t.kind <;> simp [kappa,half,he,orthogonal,quaternionic] at ha ⊢ <;> omega

/-- Both prescribed outer signatures are retained, including the signs on the
orthogonal source. No orbit or cycle data are part of the input. -/
theorem outer (h : Split t u v κ) (hp : 0 < κ) :
    ∃ (xs : DualPart) (g : Setup t.kind xs (u.p,u.q)), xs.sum = t.dim ∧
      start g = u ∧ finish g = v ∧ kappa t.kind xs.sum (u.p+u.q) = κ := by
  have a : Allowed t.kind t.dim := ⟨h.size,dim_parity t⟩
  have hn := dim_parity u
  rw [h.src] at hn
  have he : u.dim + κ = splitRank t.kind t.dim := by
    rw [h.ambient]
    cases e : t.kind <;> simp [half,e,splitRank]
  obtain ⟨ys,hy,ho,hb⟩ := compatible a hn hp he
  have hu := u.valid
  rw [h.src] at hu
  let g : Setup t.kind ys (u.p,u.q) :=
    ⟨ho,hb,hy.symm ▸ h.size,by rw [hy]; exact a.parity,hu⟩
  have hk : kappa t.kind ys.sum (u.p+u.q) = κ := hy.symm ▸ rank_eq h
  refine ⟨ys,g,hy,?_,?_,hk⟩
  · cases u
    simp only [start,Signature.mk.injEq,and_true]
    exact h.src.symm
  cases v
  simp only [finish,finalSig,eqPair,Prod.fst_add,Prod.snd_add,hk,Signature.mk.injEq]
  exact ⟨h.tgt.symm,h.left.symm,h.right.symm⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
