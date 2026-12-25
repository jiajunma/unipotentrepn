import CombUnipotent.Orbit.Matching
import CombUnipotent.Orbit.Rank

/-!
# Surviving terms and the good-descent condition

Only the marked tests on the first row can obstruct a split lift. We
track every individual summand, before taking a weak cycle. This also
determines the complex orbit of the output of the executable algorithm.
-/

namespace BMSZ.Orbit.SYD
open BMSZ.Analysis (Kind)
open DualPart (momentDescent)

variable {s : Kind} {γ : RootType} {E F : SYD} {X Y : ILS} {xs : DualPart}
  {p a : Signs} {n j : ℕ}

theorem bd_term (ho : oddFree (ordinary γ)) (hy : Y ∈ runLift X γ p) :
    ∃ a, base X.unmark + a = p ∧ Y.unmark = a :: X.unmark ∧ mark Y = intPair a := by
  rw [run_bd ho] at hy
  split at hy
  · rename_i h
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨_,sub_add h,by simp [ILS.unmark_T],rfl⟩
  · contradiction

theorem cm_unmarked (ho : oddFree (ordinary γ) = false) (X : ILS) (p : Signs) :
    (runLift X γ p).map ILS.unmark = (X.thetaLiftToCMTerms p.1).map ILS.unmark := by
  cases γ <;> simp [ordinary, oddFree] at ho
  all_goals simp [runLift, ILS.thetaLift, ILS.thetaLift_DC, ILS.thetaLift_BM, Function.comp_def,
    ILS.unmark_T]

theorem cm_standard (ho : oddFree (ordinary γ) = false)
    (he : base X.unmark + eqPair j = eqPair n) :
    (runLift X γ (eqPair n)).map ILS.unmark = [eqPair j :: X.unmark] := by
  have h₁ : (n : ℤ) - X.sign.1 - X.firstColSign.2 = j := by
    rw [unmark_sig, unmark_fc]
    simp [base, eqPair, Prod.ext_iff] at he; omega
  have h₂ : (n : ℤ) - X.sign.2 - X.firstColSign.1 = j := by
    rw [unmark_sig, unmark_fc]
    simp [base, eqPair, Prod.ext_iff] at he; omega
  rw [cm_unmarked ho]
  simp only [eqPair, ILS.thetaLiftToCMTerms, h₁, h₂]
  simp [ILS.augment, absPair]

def splitList (X : ILS) : List SYD :=
  (if 0 < (mark X).1 then [(0,0) :: remove X.unmark (1,0)] else []) ++
  (if 0 < (mark X).2 then [(0,0) :: remove X.unmark (0,1)] else [])

theorem cm_split (ho : oddFree (ordinary γ) = false)
    (he : base X.unmark = eqPair (n+1)) :
    (runLift X γ (eqPair n)).map ILS.unmark = splitList X := by
  have h₁ : (n : ℤ) - X.sign.1 - X.firstColSign.2 = -1 := by
    rw [unmark_sig, unmark_fc]
    simp [base, eqPair, Prod.ext_iff] at he; omega
  have h₂ : (n : ℤ) - X.sign.2 - X.firstColSign.1 = -1 := by
    rw [unmark_sig, unmark_fc]
    simp [base, eqPair, Prod.ext_iff] at he; omega
  rw [cm_unmarked ho]
  simp only [eqPair, ILS.thetaLiftToCMTerms, h₁, h₂]
  cases X with
  | nil => simp [splitList, mark]
  | cons x X =>
    have hp : 0 < x.1 → (x.1-1).natAbs = x.1.natAbs - 1 := by omega
    have hq : 0 < x.2 → (x.2-1).natAbs = x.2.natAbs - 1 := by omega
    by_cases h : 0 < x.1 <;> by_cases g : 0 < x.2 <;>
      simp [h, g, hp, hq, splitList, mark, ILS.augment, remove, absPair]

theorem splitList_nonempty (X : ILS) :
    splitList X ≠ [] ↔ 0 < (mark X).1 ∨ 0 < (mark X).2 := by
  simp [splitList]; omega

theorem splitList_mem (h : F ∈ splitList X) :
    ∃ a : Signs, a ≤ hd X.unmark ∧ a.1 + a.2 = 1 ∧ F = (0,0) :: remove X.unmark a := by
  simp only [splitList, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at h
  rcases h with ⟨hp,rfl⟩ | ⟨hq,rfl⟩
  · refine ⟨(1,0),?_,rfl,rfl⟩
    rw [← abs_mark]
    exact ⟨show 1 ≤ (mark X).1.natAbs by omega, Nat.zero_le _⟩
  · refine ⟨(0,1),?_,rfl,rfl⟩
    rw [← abs_mark]
    exact ⟨Nat.zero_le _, show 1 ≤ (mark X).2.natAbs by omega⟩

theorem cm_nonempty (ho : oddFree (ordinary γ) = false)
    (he : base X.unmark = eqPair (n+1)) :
    runLift X γ (eqPair n) ≠ [] ↔ 0 < (mark X).1 ∨ 0 < (mark X).2 := by
  rw [← splitList_nonempty, ← cm_split ho he]
  simp

theorem Situation.cm_base (h : Situation (ordinary γ) xs E)
    (ho : oddFree (ordinary γ) = false) :
    let d := (cols E).sum - xs.tail.sum
    (d = 0 ∧ base E + eqPair ((first xs - second xs)/2) = eqPair (xs.sum/2)) ∨
    (d = 1 ∧ first xs = second xs ∧ base E = eqPair (xs.sum/2 + 1)) := by
  intro d
  have hh := h.parity (by rw [ordinary_orthogonal,ho])
  have ht : (base E).1 = (base E).2 := h.typed.free_difference (by simp [ho])
  have hs := sum_split xs
  have hr := h.rows_eq
  have hb := base_total E
  have hi := h.good.le
  have hx := h.good.extra
  have hl := second_le_first h.part.sorted
  unfold d
  by_cases hn : (cols E).sum = xs.tail.sum
  · exact Or.inl ⟨by omega,by ext <;> simp [eqPair] <;> omega⟩
  · have he := h.good.balanced hn
    exact Or.inr ⟨by omega,he,by ext <;> simp [eqPair] <;> omega⟩

/-- On this domain a lift either simply prepends its positive pair, or
deletes one signed row and prepends the zero pair at a balanced head. -/
theorem Situation.term_cases (h : Situation (ordinary γ) xs X.unmark)
    (hp : p.1 + p.2 = xs.sum) (hb : oddFree (ordinary γ) = false → p.1 = p.2)
    (hy : Y ∈ runLift X γ p) :
    let E := X.unmark
    let d := (cols E).sum - xs.tail.sum
    (d = 0 ∧ ∃ a, base E + a = p ∧ Y.unmark = a :: E) ∨
    (d = 1 ∧ ∃ a : Signs, a ≤ hd E ∧ a.1 + a.2 = 1 ∧ Y.unmark = (0,0) :: remove E a) := by
  by_cases ho : oddFree (ordinary γ)
  · obtain ⟨a,he,ht,_⟩ := bd_term ho hy
    exact Or.inl ⟨Nat.sub_eq_zero_of_le (h.good.naive (Or.inl
      (by rw [ordinary_orthogonal,ho]))).le, a,he,ht⟩
  · have hf : oddFree (ordinary γ) = false := by simpa using ho
    have hh := hb hf
    have he : p = eqPair (xs.sum/2) := Prod.ext (by simp [eqPair]; omega)
      (by simp [eqPair]; omega)
    have hu := List.mem_map_of_mem (f := ILS.unmark) hy
    rw [he] at hu
    rcases h.cm_base hf with ⟨hd,ht⟩ | ⟨hd,_,ht⟩
    · rw [cm_standard hf ht] at hu
      exact Or.inl ⟨hd,_,ht.trans he.symm,List.mem_singleton.mp hu⟩
    · rw [cm_split hf ht] at hu
      exact Or.inr ⟨hd,splitList_mem hu⟩

/-- The equality is of column functions, so trailing zeros are harmless. -/
def HasShape (E : SYD) (xs : DualPart) : Prop :=
  ∀ i, (cols E).getD i 0 = xs.getD i 0

theorem HasShape.diagram_eq (h : HasShape E xs) (hs : xs.SortedGE) :
    diagram (cols E) (sorted E) = diagram xs hs := Orbit.diagram_eq _ _ h

theorem HasShape.size (h : HasShape E xs) (hs : xs.SortedGE) :
    (cols E).sum = xs.sum := by
  rw [← card_diagram (sorted E), h.diagram_eq hs, card_diagram]

theorem get_tail (xs : DualPart) (i : ℕ) : xs.getD (i+1) 0 = xs.tail.getD i 0 := by
  cases xs <;> rfl

theorem Situation.grow_shape (h : Situation s xs E)
    (hd : (cols E).sum - xs.tail.sum = 0) (hp : p.1+p.2 = xs.sum)
    (he : base E + a = p) : HasShape (a :: E) xs := by
  have hn := h.good.le
  have ht := base_total E
  have hs := sum_split xs
  intro i
  cases i with
  | zero =>
    change rows (a :: E) = first xs
    rw [rows]
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at he
    omega
  | succ i =>
    rw [get_tail, tail_cols, List.tail_cons, h.shape, momentDescent, hd,
      DualPart.addFirst_zero, get_tail]

theorem Situation.cut_shape (h : Situation s xs E)
    (hd₁ : (cols E).sum - xs.tail.sum = 1) (ha : a ≤ hd E) (he : a.1 + a.2 = 1) :
    HasShape ((0,0) :: remove E a) xs := by
  have hh := h.good.balanced (by omega)
  have hr := remove_rows ha
  have hu := h.rows_eq
  intro i
  match i with
  | 0 =>
    change rows ((0,0) :: remove E a) = first xs
    rw [rows]
    dsimp
    omega
  | 1 =>
    change rows (remove E a) = second xs
    omega
  | i+2 =>
    have ht := h.shape (i+1)
    rw [get_tail, momentDescent, get_tail (DualPart.addFirst _ _), tail_addFirst, tail_cols] at ht
    rw [get_tail xs, get_tail xs.tail]
    exact ht

theorem Situation.lift_shape (h : Situation (ordinary γ) xs X.unmark)
    (hp : p.1 + p.2 = xs.sum) (hb : oddFree (ordinary γ) = false → p.1 = p.2)
    (hy : Y ∈ runLift X γ p) : HasShape Y.unmark xs := by
  rcases h.term_cases hp hb hy with ⟨hd,a,he,hy'⟩ | ⟨hd,a,ha,he,hy'⟩
  · rw [hy']; exact h.grow_shape hd hp he
  · rw [hy']; exact h.cut_shape hd ha he

theorem Situation.lift_descend (h : Situation (ordinary γ) xs X.unmark)
    (hp : p.1 + p.2 = xs.sum) (hb : oddFree (ordinary γ) = false → p.1 = p.2)
    (hy : Y ∈ runLift X γ p) :
    ∃ F, descend? Y.unmark (sig X.unmark) = some F ∧ point F = point X.unmark := by
  rcases h.term_cases hp hb hy with ⟨_,a,_,hy'⟩ | ⟨_,a,ha,_,hy'⟩
  · rw [hy']
    simp only [descend?, List.tail_cons, le_refl, ite_true]
    refine ⟨_,rfl,?_⟩
    rw [show sig X.unmark - sig X.unmark = (0,0) from Prod.ext (Nat.sub_self _) (Nat.sub_self _)]
    cases X.unmark <;> simp [augment, show ((0,0) : Signs) = 0 from rfl]
  · rw [hy']
    have he := remove_sig ha
    simp only [descend?, List.tail_cons, ite_eq_left (le_of_add he), sub_of_add he]
    refine ⟨_,rfl,?_⟩
    have he' : a + (hd X.unmark - a) = hd X.unmark := sub_add ha
    rw [remove, augment, he']
    exact point_pad _

end BMSZ.Orbit.SYD
