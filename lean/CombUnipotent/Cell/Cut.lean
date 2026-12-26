import CombUnipotent.Cell.Total

/-! # Multiplicity one after numerical truncation of the actual induction -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

theorem Strips.stationary (h : Strips 0 P Q) : P = Q := by
  have hl := Pieri.card_mono h.left
  have hr := Pieri.card_mono h.right
  have ht := h.size
  unfold Bad.rank at ht
  exact Prod.ext (Pieri.horizontal_eq h.left (by omega)) (Pieri.horizontal_eq h.right (by omega))

theorem Widths.stop (h : Widths m d) {i : ℕ} (hi : d 0 ≤ i) : m i = 0 :=
  Nat.eq_zero_of_not_pos (mt (h i 0).mp hi.not_gt)

theorem Chain.frozen (h : Widths m d) (x : Chain b m) (i : ℕ) (hi : d 0 ≤ i) :
    x.shape i = x.shape (d 0) := by
  induction i,hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have hs := x.strips i
    rw [Widths.stop h hi] at hs
    exact hs.stationary.symm.trans ih

def Chain.forget (h : Widths m d) (x : Chain b m) (he : x.shape (d 0) = Q) :
    Walk b m (d 0) Q where
  shape := x.shape
  start := initial_iff.mp x.start
  strips i _ := x.strips i
  stop i hi := (x.frozen h i hi).trans he

def Walk.upgrade (h : Widths m d) (x : Walk b m (d 0) Q) (he : Accepted b m (d 0) Q) :
    Chain b m where
  shape := x.shape
  start := initial_iff.mpr x.start
  strips i := by
    rcases lt_or_ge i (d 0) with hi|hi
    · exact x.strips i hi
    rw [x.stop i hi,x.stop (i+1) (by omega),h.stop hi]
    exact ⟨Pieri.horizontal_self _,Pieri.horizontal_self _,rfl⟩
  minimal i := by
    rcases lt_or_ge i (d 0) with hi|hi
    · exact x.test_iff.mp he i hi
    rw [x.stop i hi,x.stop (i+1) (by omega),h.stop hi]
    simp [MinDegree]

def cutMult (b : Board) (m : ℕ → ℕ) (N : ℕ) (Q : Pair) :=
  if Accepted b m N Q then multiplicity b m N Q else 0

def cutIndices (b : Board) (m : ℕ → ℕ) (N : ℕ) (Q : Pair) :
    Fin (cutMult b m N Q) ≃ {_x : Walk b m N Q // Accepted b m N Q} := by
  unfold cutMult
  split
  · next h => exact (Walk.indices b m N Q).trans (subtypeUnivEquiv (fun _ ↦ h)).symm
  · next h =>
    letI : IsEmpty {_x : Walk b m N Q // Accepted b m N Q} := ⟨fun x ↦ h x.prop⟩
    exact equivOfIsEmpty _ _

def cutEquiv (h : Widths m d) (b : Board) (Q : Pair) :
    Fin (cutMult b m (d 0) Q) ≃ {c : Chain b m // c.shape (d 0) = Q} :=
  (cutIndices b m (d 0) Q).trans {
    toFun x := ⟨x.val.upgrade h x.prop,x.val.stop (d 0) le_rfl⟩
    invFun c := ⟨c.val.forget h c.prop,(c.val.forget h c.prop).test_iff.mpr
      (fun i _ ↦ c.val.minimal i)⟩
    left_inv _ := rfl
    right_inv _ := rfl }

theorem cut_exact (h : Widths m d) (b : Board) (Q : Pair) :
    cutMult b m (d 0) Q = if ∃ c : Chain b m, c.shape (d 0) = Q then 1 else 0 := by
  let e := cutEquiv h b Q
  split
  · next he =>
    rw [← Nat.card_fin (cutMult b m (d 0) Q),Nat.card_congr e,Nat.card_eq_one_iff_unique]
    obtain ⟨c,hc⟩ := he
    exact ⟨⟨fun u v ↦ Subtype.ext (Chain.end_injective h (u.prop.trans v.prop.symm))⟩,
      ⟨⟨c,hc⟩⟩⟩
  · next he =>
    exact Nat.eq_zero_of_not_pos (fun hp ↦ he ⟨(e ⟨0,hp⟩).val,(e ⟨0,hp⟩).prop⟩)

open DualPart Orbit
open Analysis (Kind)
variable {xs : DualPart} {γ : RootType} {s : Kind}

theorem good_mult (h : OrbitInput xs γ) (P : Pair) :
    cutMult (goodBoard xs γ) (factors xs) (halves xs 0) P =
    if ∃ w : Selected xs γ, shapes xs γ w.val = P then 1 else 0 := by
  rw [cut_exact (widths h.sorted)]
  have he : (∃ c : G xs γ, goodEnd c = P) ↔
      (∃ w : Selected xs γ, shapes xs γ w.val = P) := by
    rw [← (goodChains h).exists_congr_right]
    simp only [goodChains_end]
  exact if_congr he rfl rfl

theorem bad_mult (hs : xs.SortedGE) (h : Bad.Valid xs s) (P : Pair) :
    cutMult (badBoard xs s) (factors (doubleRows xs)) (halves (doubleRows xs) 0) P =
    if Bad.shapes (diagram xs hs) = P then 1 else 0 := by
  rw [cut_exact (widths (xs := doubleRows xs) (glRaw_sorted [] xs))]
  refine if_congr ⟨?_,?_⟩ rfl rfl
  · rintro ⟨x,rfl⟩
    exact (bad_end hs h x).symm
  · intro he
    exact ⟨badChain hs h,(bad_end hs h _).trans he⟩

end

end BMSZ.Counting.Symbols
