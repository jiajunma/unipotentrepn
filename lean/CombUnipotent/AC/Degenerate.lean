import CombUnipotent.AC.Equalize
import CombUnipotent.AC.JoinedRanks

/-! # The five elementary skew specializations in the full classical groups -/

noncomputable section
namespace BMSZ.AC.Rows
open Module Orbit

variable {o : Bool} {d : ℕ} {p q : Nat.Partition d} {s t : Multiset ℕ}

theorem pairedParts.add (h : pairedParts o s) (g : pairedParts o t) :
    pairedParts o (s+t) := by
  intro k hk hs
  rw [Multiset.count_add]
  exact (h k hk hs).add (g k hk hs)

theorem pairedParts.lengths (o a : Bool) (n : ℕ) (ha : a = false → single o (n+1)) :
    pairedParts o (Block.lengths a n) := by
  cases a
  · exact pairedParts.one (ha rfl)
  · exact pairedParts.two o _

theorem family_of_active (hp : allowed o p) (I : List ℕ) (hi : I.Nodup)
    (h : ∀ k, k ∉ I → row p k = row q k)
    (ha : pairedParts o (I.map (row p)))
    (hF : Family o (I.map (row p)) (I.map (row q))) :
    Family o p.parts q.parts := by
  obtain ⟨r, hr, hs, ht⟩ := split_parts hp I hi ha h
  exact (hF.restore hr).relabel (by simpa only [residual_add] using hs)
    (by simpa only [residual_add] using ht)

theorem family_of_transfer (hp : allowed o p) (I : List ℕ) (hi : I.Nodup)
    (h : ∀ k, k ∉ I → row p k = row q k)
    (a b : Bool) (n m : ℕ) (hn : m ≤ n)
    (ha : a = false → single o (n+1)) (hb : b = false → single o (m+1))
    (hm : b = false → 0 < m)
    (he : I.map (row p) = Block.lengths a n ++ Block.lengths b m)
    (hg : I.map (row q) = Join.high a n ++ (Join.r b m :: Join.extra b m)) :
    Family o p.parts q.parts := by
  apply family_of_active hp I hi h
  · rw [he, ← Multiset.coe_add]
    exact (pairedParts.lengths o a n ha).add (pairedParts.lengths o b m hb)
  · rw [he, hg, ← Multiset.coe_add]
    have eq : ((Join.high a n ++ (Join.r b m :: Join.extra b m) : List ℕ) : Multiset ℕ) =
        Join.lengths a b n m := by
      rw [← Multiset.coe_add, add_comm, Multiset.coe_add]
      rfl
    rw [eq]
    exact transfer_family o a b n m hn ha hb hm

theorem single_next {n : ℕ} (h : single o n) : single (!o) (n+1) := by
  cases o <;> simp [single, Nat.even_iff, Nat.odd_iff] at h ⊢ <;> omega

theorem single_two (o : Bool) (n : ℕ) : single o (n+2) ↔ single o n := by
  cases o <;> simp [single, Nat.even_iff, Nat.odd_iff] <;> omega

theorem step_family (h : step o p q) : Family o p.parts q.parts := by
  obtain ⟨hp, _, h⟩ := h
  cases h with
  | @equalize i j ij _ b gap left right rest =>
    have e : row p i = row q j + 1 := by omega
    apply family_of_active hp [i,j] (by simp [ij.ne])
    · intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
      exact rest k hk.1 hk.2
    · simp only [List.map_cons,List.map_nil,e,right]
      exact pairedParts.two _ _
    · simp only [List.map_cons,List.map_nil,e,right,gap]
      exact equalize_family _ _ (single_next b)
  | @two i j ij a b gap left right rest =>
    let n := row p i - 1
    have e : n+1 = row p i := by unfold n; omega
    refine family_of_transfer hp [i,j] (by simp [ij.ne]) ?_ false false n (row q j+1)
      (by omega) ?_ ?_ (by omega) ?_ ?_
    · intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
      exact rest k hk.1 hk.2
    · intro _
      rw [e, ← single_two, ← left]
      exact a
    · exact fun _ ↦ (single_two _ _).mpr b
    · simp [Block.lengths, e, right]
    · simp [Join.high, Join.r, Join.extra, left]
      omega
  | @split i j ij a _ same gap left r₁ r₂ rest =>
    let n := row p i - 1
    have e : n+1 = row p i := by unfold n; omega
    refine family_of_transfer hp [i,j,j+1] (by simp; omega) ?_ false true n (row q j)
      (by omega) ?_ (by simp) (by simp) ?_ ?_
    · intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
      exact rest k hk.1 hk.2.1 hk.2.2
    · intro _
      rw [e, ← single_two, ← left]
      exact a
    · simp [Block.lengths, e, r₁, r₂, same]
    · simp [Join.high, Join.r, Join.extra, left, same]
      omega
  | @merge i j ij _ same b gap l₁ l₂ right rest =>
    let n := row p i - 1
    have e : n+1 = row p i := by unfold n; omega
    refine family_of_transfer hp [i,i+1,j] (by simp; omega) ?_ true false n (row q j+1)
      (by omega) (by simp) (fun _ ↦ (single_two _ _).mpr b) (by omega) ?_ ?_
    · intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
      exact rest k hk.1 hk.2.1 hk.2.2
    · simp [Block.lengths, e, right]
      omega
    · simp [Join.high, Join.r, Join.extra, same]
      omega
  | @paired i j ij _ same _ same' gap l₁ l₂ r₁ r₂ rest =>
    let n := row p i - 1
    have e : n+1 = row p i := by unfold n; omega
    refine family_of_transfer hp [i,i+1,j,j+1] (by simp; omega) ?_ true true n (row q j)
      (by omega) (by simp) (by simp) (by simp) ?_ ?_
    · intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
      exact rest k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
    · simp [Block.lengths, e, r₁, r₂, same']
      omega
    · simp [Join.high, Join.r, Join.extra, same, same']
      omega

theorem degenerations {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : ClassicalSpace V) (o : Bool) : Degenerations P o :=
  fun he _ _ h ↦ (step_family h).closure he

end BMSZ.AC.Rows
