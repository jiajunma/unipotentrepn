import CombUnipotent.MYD.CycleNonzero

/-! # Integral cycles of marked diagrams

Represent a marked diagram by its row function with finite support.
The coefficients of a cycle add as integers, including when several
lists differ by trailing zeros. No count of lists is used as a
substitute for equality of integral cycles.
-/

namespace ILS

def markedRows (X : ILS) (i : ℕ) := X.getD i (0,0)

abbrev MarkedPoint := Set.range markedRows

def marked (X : ILS) : MarkedPoint := ⟨markedRows X,X,rfl⟩

abbrev MarkedCycle := MarkedPoint →₀ ℤ

theorem marked_eq {X Y : ILS} : X.marked = Y.marked ↔ ∀ i, X.markedRows i = Y.markedRows i :=
  Subtype.ext_iff.trans funext_iff

@[simp] theorem marked_pad (X : ILS) : (X ++ [(0,0)] : ILS).marked = X.marked := by
  apply marked_eq.mpr
  intro i
  induction X generalizing i with
  | nil => cases i <;> simp [markedRows]
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem signedRows_eq (X : ILS) (i : ℕ) :
    signedRows X i = ((X.markedRows i).1.natAbs,(X.markedRows i).2.natAbs) := by
  induction X generalizing i with
  | nil => simp [signedRows,markedRows,unmark]
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem signed_of_marked {X Y : ILS} (he : X.marked = Y.marked) : X.signedRows = Y.signedRows := by
  ext i <;> rw [signedRows_eq,signedRows_eq,marked_eq.mp he]

def readRows (n : ℕ) (x : MarkedPoint) : ILS := (List.range n).map x.val

theorem readRows_marked {X : ILS} {n : ℕ} (h : X.length = n) :
    readRows n X.marked = X := by
  apply List.ext_getElem (by simp [readRows,h])
  intro i _ hi
  simp [readRows,marked,markedRows,List.getD,List.getElem?_eq_getElem hi]

end ILS

namespace ACResult
open scoped Classical
variable {L R : ACResult} {n : ℕ}

def UnitCoeffs (L : ACResult) : Prop := ∀ r ∈ L, r.1 = 1

def marks (L : ACResult) : List ILS.MarkedPoint := L.map fun r ↦ ILS.marked r.2

/-- The image of the output list in the free abelian group in (11.1). -/
noncomputable def realize (L : ACResult) : ILS.MarkedCycle :=
  (L.map fun r ↦ Finsupp.single (ILS.marked r.2) r.1).sum

theorem realize_perm (h : L.Perm R) : L.realize = R.realize := (h.map _).sum_eq

@[simp] theorem realize_nil : realize [] = 0 := rfl

@[simp] theorem realize_append (A B : ACResult) :
    realize (A ++ B) = A.realize + B.realize := by simp [realize]

theorem realize_count (h : L.UnitCoeffs) (x : ILS.MarkedPoint) :
    L.realize x = (L.marks.count x : ℤ) := by
  induction L with
  | nil => simp [marks]
  | cons a L ih =>
    have hh := h a List.mem_cons_self
    have ht := ih (fun r hr ↦ h r (List.mem_cons_of_mem _ hr))
    rw [show a :: L = [a] ++ L from rfl,realize_append,add_apply,ht]
    simp only [realize,hh,
      marks,List.singleton_append,List.map_cons,List.count_cons,beq_iff_eq]
    split_ifs <;> grind

theorem mem_realize (h : L.UnitCoeffs) (x : ILS.MarkedPoint) :
    x ∈ L.realize.support ↔ ∃ r ∈ L, ILS.marked r.2 = x := by
  rw [Finsupp.mem_support_iff,realize_count h]
  simp [List.count_eq_zero,marks]

theorem realize_ne_zero (h : L.UnitCoeffs) : L.realize ≠ 0 ↔ L ≠ [] := by
  refine ⟨fun hn he ↦ hn (he ▸ realize_nil),fun hn he ↦ ?_⟩
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ hn
  have hm := (mem_realize h _).mpr ⟨r,hr,rfl⟩
  simp [he] at hm

theorem marks_nodup (h : L.IsMultiplicityFree) : L.marks.Nodup := by
  rw [marks,List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact h.2.imp fun hn he ↦ hn (ILS.signed_of_marked he)

theorem realize_one (h : L.IsMultiplicityFree) (x : ILS.MarkedPoint)
    (hx : x ∈ L.realize.support) : L.realize x = 1 := by
  rw [realize_count h.1, List.count_eq_one_of_mem (marks_nodup h) ?_, Nat.cast_one]
  exact List.mem_map.mpr ((mem_realize h.1 x).mp hx)

theorem realize_eq_iff (h : L.UnitCoeffs) (h' : R.UnitCoeffs) :
    L.realize = R.realize ↔ L.marks.Perm R.marks := by
  rw [Finsupp.ext_iff,List.perm_iff_count]
  simp only [realize_count h,realize_count h',Nat.cast_inj]

theorem read_marks (h : L.UnitCoeffs) (hw : L.Width n) :
    L.marks.map (fun x ↦ ((1 : ℤ),ILS.readRows n x)) = L := by
  rw [marks,List.map_map,← List.map_id (l := L)] -- restore both maps on the same source
  simp only [List.map_map,Function.comp_id]
  apply List.map_congr_left
  intro r hr
  exact Prod.ext (h r hr).symm (ILS.readRows_marked (hw r hr))

/-- Equality of integral cycles can be tested by permutation of two
unit-coefficient presentations of the same width. -/
theorem realize_eq_iff_perm (h : L.UnitCoeffs) (h' : R.UnitCoeffs)
    (hw : L.Width n) (hw' : R.Width n) : L.realize = R.realize ↔ L.Perm R := by
  refine ⟨fun he ↦ ?_,realize_perm⟩
  have hp := ((realize_eq_iff h h').mp he).map (fun x ↦ ((1 : ℤ),ILS.readRows n x))
  rwa [read_marks h hw,read_marks h' hw'] at hp

theorem UnitCoeffs.truncPlus (h : L.UnitCoeffs) : L.truncPlus.UnitCoeffs := by
  intro r hr
  obtain ⟨⟨c,E⟩,hm,he⟩ := List.mem_filterMap.mp hr
  have hc : c = 1 := h _ hm
  cases E with
  | nil => contradiction
  | cons a E =>
    simp only at he
    split at he <;> grind

theorem UnitCoeffs.truncMinus (h : L.UnitCoeffs) : L.truncMinus.UnitCoeffs := by
  intro r hr
  obtain ⟨⟨c,E⟩,hm,he⟩ := List.mem_filterMap.mp hr
  have hc : c = 1 := h _ hm
  cases E with
  | nil => contradiction
  | cons a E =>
    simp only at he
    split at he <;> grind

end ACResult
