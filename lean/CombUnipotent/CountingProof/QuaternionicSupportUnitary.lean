import CombUnipotent.CountingProof.QuaternionicSupportMixed

/-!
# Fixed signatures in type A and its cover

Apply the signed-list description of (7.11) and the split of (2.6).
Here there is no parity constraint on the individual cuts.
-/

namespace BMSZ.TypeA

open Orbit Orbit.SYD DualPart.Iteration

variable {xs g b : DualPart} {cv : Bool}

private theorem signs_range (hs : xs.SortedGE) :
    2 * evenRowSum xs ≤ xs.sum ∧ ∀ z : Signs,
      (∃ E : SYD, cols E = xs ∧ sig E = z) ↔
        z.1 + z.2 = xs.sum ∧ evenRowSum xs ≤ min z.1 z.2 := by
  induction xs using List.twoStepInduction with
  | nil =>
    refine ⟨le_rfl,fun z ↦ ⟨?_,?_⟩⟩
    · rintro ⟨E,hE,rfl⟩
      exact ⟨E.sig_total.trans (congrArg List.sum hE), Nat.zero_le _⟩
    · rintro ⟨hz,_⟩
      rw [List.sum_nil] at hz
      exact ⟨[],rfl,Prod.ext (show 0 = _ by omega) (show 0 = _ by omega)⟩
  | singleton x =>
    refine ⟨Nat.zero_le _,fun z ↦ ⟨?_,?_⟩⟩
    · rintro ⟨E,hE,rfl⟩
      exact ⟨E.sig_total.trans (congrArg List.sum hE), Nat.zero_le _⟩
    · rintro ⟨hz,_⟩
      exact ⟨[z],by simp [cols, rows, hz],by simp [sig, fc]⟩
  | cons_cons x y l ih =>
    obtain ⟨hxy,ht⟩ := sorted_cons.mp hs
    rw [first_cons] at hxy
    obtain ⟨hy,hl⟩ := sorted_cons.mp ht
    obtain ⟨hb,hr⟩ := ih hl
    rw [evenRowSum, List.sum_cons, List.sum_cons]
    refine ⟨by omega,fun z ↦ ⟨?_,?_⟩⟩
    · rintro ⟨(_|⟨a,(_|⟨b,E⟩)⟩),he,rfl⟩
      · contradiction
      · simp [cols] at he
      obtain ⟨hx,hy,hl⟩ := List.cons.inj he |>.imp_right List.cons.inj
      have hu := (hr (sig E)).mp ⟨E,hl,rfl⟩
      rw [sig_pair]
      simp only [rows] at hx hy
      dsimp only
      omega
    · rintro ⟨hz,hp⟩
      let i := min (x-y) (z.1-y-evenRowSum l)
      let w : Signs := (z.1-y-i,z.2-y-(x-y-i))
      obtain ⟨E,he,hw⟩ := (hr w).mpr (by dsimp [w,i]; omega)
      have he' : rows E = first l := by rw [← he, first_cols]
      refine ⟨(i,x-y-i) :: (y-first l,0) :: E,?_,?_⟩
      · simp only [cols, rows, he, he', List.cons.injEq, and_true]
        unfold i
        omega
      · rw [sig_pair, hw, he']
        apply Prod.ext <;> dsimp [w,i] <;> omega

theorem unitaryCount_positive (hs : xs.SortedGE) (h : Split xs (required cv xs) g b)
    (z : Signs) :
    0 < unitaryCount cv xs z ↔
      z.1 + z.2 = xs.sum ∧ b.sum + evenRowSum g ≤ min z.1 z.2 := by
  rw [unitaryCount, unitaryList_split hs h, h.total]
  constructor
  · intro hn
    obtain ⟨E,he⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hn)
    obtain ⟨hc,rfl⟩ := (fixedList_mem h.sortedG _ _).mp he
    have ht := ((signs_range h.sortedG).2 E.sig).mp ⟨E,hc,rfl⟩
    dsimp only [addPair]
    omega
  · intro hz
    obtain ⟨E,he,hz'⟩ := ((signs_range h.sortedG).2 (residual z b.sum)).mpr
      (by dsimp only [residual]; omega)
    have hm := (fixedList_mem h.sortedG b.sum z).mpr
      ⟨he,(add_iff (by omega) (by omega)).mpr hz'⟩
    exact List.length_pos_of_mem hm

theorem unitaryCount_positive_iff (hs : xs.SortedGE) (cv : Bool) (z : Signs) :
    let e := required cv xs
    0 < unitaryCount cv xs z ↔ Paired xs e ∧ z.1 + z.2 = xs.sum ∧
      (halfOther xs e).sum + evenRowSum (parityRows xs e) ≤ min z.1 z.2 := by
  intro e
  by_cases h : Paired xs e
  · rw [and_iff_right h]
    exact unitaryCount_positive hs (h.split hs) z
  · have hn := mt (split_iff hs e).mp h
    rw [no_split (cv := cv) hs hn]
    simp [h]

end BMSZ.TypeA
