import CombUnipotent.CountingProof.AWeights

/-! # An executable unitary count from the rows of the dual orbit -/

namespace BMSZ.TypeA
open Orbit

variable {xs : DualPart} {E : SYD} {μ : YoungDiagram}

def signedList : DualPart → List SYD
  | [] => [[]]
  | x :: xs =>
    (List.range (x - first xs + 1)).flatMap fun i ↦
      (signedList xs).map fun F ↦ (i,x - first xs - i) :: F

theorem signedList_mem (hs : xs.SortedGE) :
    E ∈ signedList xs ↔ E.cols = xs := by
  induction xs generalizing E with
  | nil => cases E <;> simp [signedList,SYD.cols]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := sorted_cons.mp hs
    rw [signedList,List.mem_flatMap]
    constructor
    · rintro ⟨i,hi,h⟩
      obtain ⟨F,hF,rfl⟩ := List.mem_map.mp h
      have hc := (ih hxs).mp hF
      have hr : SYD.rows F = first xs := by rw [← hc,SYD.first_cols]
      rw [List.mem_range] at hi
      simp only [SYD.cols,SYD.rows,hc,List.cons.injEq,and_true]
      omega
    · intro he
      cases E with
      | nil => simp [SYD.cols] at he
      | cons a F =>
        obtain ⟨ha,hF⟩ := List.cons.inj (show SYD.rows (a :: F) :: SYD.cols F = _ from he)
        have hr : SYD.rows F = first xs := by rw [← hF,SYD.first_cols]
        rw [SYD.rows] at ha
        refine ⟨a.1,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨F,(ih hxs).mpr hF,?_⟩⟩
        exact congrArg (fun s : Signs ↦ s :: F) (Prod.ext rfl (by dsimp; omega))

theorem signedList_nodup (xs : DualPart) : (signedList xs).Nodup := by
  induction xs with
  | nil => simp [signedList]
  | cons x xs ih =>
    rw [signedList,List.nodup_flatMap]
    refine ⟨fun _ _ ↦ ih.map (by simp [Function.Injective]),?_⟩
    apply (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp
    intro i j hij
    apply List.disjoint_left.mpr
    rintro _ h k
    obtain ⟨F,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨G,_,he⟩ := List.mem_map.mp k
    exact hij (congrArg Prod.fst (List.cons.inj he).1.symm)

def addPair (u : Signs) (m : ℕ) : Signs := (u.1+m,u.2+m)

def fixedList (xs : DualPart) (m : ℕ) (pq : Signs) : List SYD :=
  (signedList xs).filter fun E ↦ decide (addPair (SYD.sig E) m = pq)

theorem fixedList_mem (hs : xs.SortedGE) (m : ℕ) (pq : Signs) :
    E ∈ fixedList xs m pq ↔ E.cols = xs ∧ addPair E.sig m = pq := by
  simp [fixedList,signedList_mem hs]

abbrev Shifted (μ : YoungDiagram) (m : ℕ) (pq : Signs) :=
  {u : UA μ // addPair (signature u.val) m = pq}

def listEquiv (μ : YoungDiagram) (m : ℕ) (pq : Signs) :
    ↥(fixedList μ.colLens m pq).toFinset ≃ {e : Signed μ // addPair e.val.sig m = pq} where
  toFun e :=
    let h := (fixedList_mem μ.colLens_sorted m pq).mp (List.mem_toFinset.mp e.property)
    ⟨⟨e.val,h.1⟩,h.2⟩
  invFun e := ⟨e.val.val,List.mem_toFinset.mpr
    ((fixedList_mem μ.colLens_sorted m pq).mpr ⟨e.val.property,e.property⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def shiftedSigns (μ : YoungDiagram) (m : ℕ) (pq : Signs) :
    Shifted μ m pq ≃ {e : Signed μ // addPair e.val.sig m = pq} :=
  (unitaryEquiv μ).subtypeEquiv fun u ↦ by rw [unitary_signature]

theorem fixedList_card (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (m : ℕ) (pq : Signs) :
    (fixedList xs m pq).length = Nat.card (Shifted (diagram xs hs) m pq) := by
  have h : (diagram xs hs).colLens = xs := YoungDiagram.colLens_ofColLens hp
  have hn : (fixedList xs m pq).Nodup := (signedList_nodup _).filter _
  rw [Nat.card_congr (shiftedSigns _ _ _),← Nat.card_congr (listEquiv _ _ _),
    Nat.card_eq_fintype_card,Fintype.card_coe,h,
    List.toFinset_card_of_nodup hn]

theorem goodCount (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (pq : Signs) :
    (fixedList xs 0 pq).length = Nat.card (UnitFixed (diagram xs hs) pq) :=
  fixedList_card hs hp 0 pq

end BMSZ.TypeA
