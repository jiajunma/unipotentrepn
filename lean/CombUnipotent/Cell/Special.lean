import CombUnipotent.Cell.BadColumns

/-! # The special bipartition in the truncated-induction support -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

open DualPart DualPart.Weyl Orbit
open Analysis (Kind)

variable {a : ℕ → ℤ} {m d : ℕ → ℕ} {xs : DualPart} {γ : RootType}
  {s : Kind} {b : Board} {P : Pair} {t : ℕ}

/-- Interlacing for (1,1) and (1,0), written on the sign-twisted diagrams.
In defect zero the preferred ordering has the larger first column on the left. -/
def Interlaces (full : Bool) (P : Pair) :=
  if full then
    ∀ j, P.2.colLen (j+1) ≤ P.1.colLen j ∧ P.1.colLen j ≤ P.2.colLen j + 1
  else
    ∀ j, P.1.colLen (j+1) ≤ P.2.colLen j + 1 ∧ P.2.colLen j ≤ P.1.colLen j

def Special (full : Bool) (P : Pair) :=
  Interlaces full P ∨ (full = false ∧ Interlaces full P.swap)

theorem alternating (f : ℕ → ℤ) : Antitone f ↔
    ∀ j, f (2*j+2) ≤ f (2*j+1) ∧ f (2*j+1) ≤ f (2*j) := by
  constructor
  · intro h j
    exact ⟨h (by omega),h (by omega)⟩
  · intro h
    apply antitone_nat_of_succ_le
    intro i
    obtain ⟨j,rfl|rfl⟩ : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2,by omega⟩
    · exact (h j).2
    · exact (h j).1

theorem left_value {x : Path b.entry m} (h : Reads b (x.added t) P) (j : ℕ) :
    x.value t (b.left j) = (P.1.colLen j : ℤ) - j - b.full.toNat := by
  rw [Path.value,Board.left_entry,← h.1,Board.L]
  omega

theorem right_value {x : Path b.entry m} (h : Reads b (x.added t) P) (j : ℕ) :
    x.value t (b.right j) = (P.2.colLen j : ℤ) - j := by
  rw [Path.value,Board.right_entry,← h.2,Board.R]
  omega

theorem interlace_iff {x : Path b.entry m} (h : Reads b (x.added t) P) :
    Interlaces b.full P ↔ Antitone (x.value t) := by
  rw [alternating,Interlaces]
  cases hb : b.full
  · simp only [Bool.false_eq_true,ite_false]
    apply forall_congr'
    intro j
    have hf := left_value h j
    have hg := left_value h (j+1)
    have hh := right_value h j
    simp [Board.left,Board.right,hb,show 2*(j+1)=2*j+2 by omega] at hf hg hh
    omega
  · simp only [ite_true]
    apply forall_congr'
    intro j
    have hf := right_value h j
    have hg := right_value h (j+1)
    have hh := left_value h j
    simp [Board.left,Board.right,hb,show 2*(j+1)=2*j+2 by omega] at hf hg hh
    omega

theorem initial_plus (ha : TwoRows a) (h : Widths m d) :
    Antitone (fun i ↦ a i + (d i : ℤ)) :=
  fun _ _ hij ↦ Int.add_le_add (ha.sorted hij) (Int.ofNat_le.mpr (h.sorted hij))

theorem bad_special (hs : xs.SortedGE) (h : Bad.Valid xs s) :
    Interlaces (Bad.odd s) (Bad.shapes (diagram xs hs)) := by
  let x := badPaths hs s ()
  apply (interlace_iff (bad_output hs h x)).mpr
  unfold Path.value
  rw [badPaths_final hs]
  exact initial_plus (badBoard xs s).twoRows (widths (glRaw_sorted [] xs))

theorem canonical_iff (h : OrbitInput xs γ) (w : Selected xs γ) :
    Interlaces (fullGroup γ) (shapes xs γ w.val) ↔ w.val = ∅ := by
  change Interlaces (goodBoard xs γ).full _ ↔ _
  rw [interlace_iff (good_output h w)]
  constructor
  · intro hs
    apply eq_empty_of_forall_notMem
    intro i hi
    have hp := (at_pos h i).mpr (mem_powerset.mp w.prop hi)
    have ht := hs (show pos γ i ≤ pos γ i+1 by omega)
    have he := out_pair xs γ w.val i
    rw [ite_eq_left hi] at he
    rw [Path.value,Path.value,goodPaths_final,(Prod.mk.inj he).1,(Prod.mk.inj he).2,
      hp.1] at ht
    have := hp.2
    omega
  · intro hw
    have he : out xs γ w.val = halves xs := by
      funext i
      simp [out,moved,swapAt,placement,hw]
    unfold Path.value
    rw [goodPaths_final,he]
    exact initial_plus (goodBoard xs γ).twoRows (widths h.sorted)

theorem flipped_D (h : OrbitInput xs .D) (w : Selected xs .D)
    (hf : Interlaces false (shapes xs .D w.val).swap) : w.val = ∅ := by
  by_cases hn : xs = []
  · subst xs
    have ht := w.prop
    simpa [selections,primitivePairs,regular] using ht
  · exact ((left_higher_D h hn w.val w.val).not_ge (hf 0).2).elim

theorem special_iff (h : OrbitInput xs γ) (w : Selected xs γ) :
    Special (fullGroup γ) (shapes xs γ w.val) ↔
      w.val = ∅ ∨ γ = .M ∧ compl xs w.val = ∅ := by
  rw [Special,canonical_iff h w]
  constructor
  · rintro (hw|⟨hf,hi⟩)
    · exact Or.inl hw
    cases γ <;> try contradiction
    · exact Or.inl (flipped_D h w hi)
    · rw [← complement_swap h.parity] at hi
      exact Or.inr ⟨rfl,(canonical_iff h (opposite w)).mp hi⟩
  · rintro (hw|⟨rfl,hc⟩)
    · exact Or.inl hw
    · refine Or.inr ⟨rfl,?_⟩
      rw [← complement_swap h.parity]
      exact (canonical_iff h (opposite w)).mpr hc

def SameLabel (full : Bool) (P Q : Pair) : Prop :=
  if full then P = Q else forgetOrder P = forgetOrder Q

theorem unique_special (h : OrbitInput xs γ) (w : Selected xs γ) :
    Special (fullGroup γ) (shapes xs γ w.val) ↔
    SameLabel (fullGroup γ) (shapes xs γ w.val) (shapes xs γ ∅) := by
  have he : ∅ ∈ selections xs γ := mem_powerset.mpr (empty_subset _)
  rw [special_iff h w,SameLabel]
  cases γ with
  | Bplus | Bminus | C => simp [fullGroup,ordered_iff w.prop he]
  | D => simp [fullGroup,unordered_D h w.prop he]
  | M =>
    simp only [fullGroup,Bool.false_eq_true,ite_false,unordered_M h.parity w.prop he,
      true_and]
    refine or_congr_right ⟨?_,?_⟩
    · intro hc
      rw [← hc,compl_invol w.prop]
    · intro hw
      rw [hw,compl_invol he]

end BMSZ.Counting.Symbols
