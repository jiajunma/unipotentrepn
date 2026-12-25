import CombUnipotent.CountingProof.ADescent

/-! # All the group labels and signatures in Construction §12.2 -/

namespace BMSZ.TypeA
open Orbit

/-- The signed rows determine each group, including the terminal label. -/
def levels (cv : Bool) : SYD → List (Bool × Signs)
  | [] => [(cv,(0,0))]
  | a :: E => (cv,SYD.sig (a::E)) :: levels (next cv (SYD.cols (a::E))) E

theorem levels_length (cv : Bool) (E : SYD) : (levels cv E).length = E.length + 1 := by
  induction E generalizing cv with
  | nil => rfl
  | cons _ _ ih => simp [levels,ih]

theorem levels_inj {cv dv : Bool} {E F : SYD} (h : levels cv E = levels dv F) :
    cv = dv ∧ E = F := by
  have hl := congrArg List.length h
  rw [levels_length,levels_length] at hl
  induction E generalizing cv dv F with
  | nil =>
    obtain rfl : F = [] := by simpa [eq_comm] using hl
    simpa [levels] using h
  | cons a E ih =>
    cases F with
    | nil => simp at hl
    | cons b F =>
      rw [levels,levels,List.cons.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨rfl,hs⟩,ht⟩ := h
      obtain rfl := (ih ht (by simpa using hl)).2
      have he : a = b := by
        rw [SYD.sig,SYD.sig,Prod.mk.injEq] at hs
        exact Prod.ext (by omega) (by omega)
      exact ⟨rfl,by rw [he]⟩

structure PUP where
  shape : YoungDiagram
  cover : Bool
  u : UA shape
  good : Good cover shape.colLens

namespace PUP

def signData (t : PUP) : SYD := (unitaryEquiv t.shape t.u).val

def group (t : PUP) := (t.cover,signature t.u.val)

def descend (t : PUP) : PUP :=
  ⟨t.shape.shiftLeft,next t.cover t.shape.colLens,t.u.descend,(lemma_12_3 t.good t.u).1⟩

def tower (t : PUP) := levels t.cover t.signData

theorem shape_eq (t : PUP) : t.signData.cols = t.shape.colLens :=
  (unitaryEquiv t.shape t.u).property

theorem signature_eq (t : PUP) : t.signData.sig = signature t.u.val :=
  unitary_signature t.u

theorem descend_eq (t : PUP) : t.descend.signData = t.signData.tail := t.u.signed_descend

theorem height (t : PUP) : t.tower.length = t.shape.rowLen 0 + 1 := by
  rw [tower,levels_length,← len_cols,t.shape_eq,YoungDiagram.length_colLens]

theorem dimension (t : PUP) :
    (signature t.u.val).1 + (signature t.u.val).2 = t.shape.card := by
  rw [← t.signature_eq,SYD.sig_total,t.shape_eq,YoungDiagram.sum_colLens_eq_card]

theorem tower_zero (t : PUP) (h : t.shape.colLens = []) : t.tower = [t.group] := by
  have he : t.signData = [] := by
    apply List.length_eq_zero_iff.mp
    rw [← len_cols,t.shape_eq,h]
    rfl
  rw [tower,group,← t.signature_eq,he]
  rfl

theorem tower_step (t : PUP) (h : t.shape.colLens ≠ []) :
    t.tower = t.group :: t.descend.tower := by
  rw [tower,tower,group,← t.signature_eq,t.descend_eq]
  change _ = _ :: levels (next t.cover t.shape.colLens) _
  rw [← t.shape_eq]
  rw [← t.shape_eq] at h
  cases he : t.signData with
  | nil => exact (h (by rw [he]; rfl)).elim
  | cons a E => rfl

theorem tower_injective : Function.Injective tower := by
  rintro ⟨μ,cv,u,hu⟩ ⟨ν,dv,v,hv⟩ h
  obtain ⟨hc,he⟩ := levels_inj h
  change cv = dv at hc
  subst dv
  change (unitaryEquiv μ u).val = (unitaryEquiv ν v).val at he
  have hm : μ.colLens = ν.colLens :=
    (unitaryEquiv μ u).property.symm.trans
      ((congrArg SYD.cols he).trans (unitaryEquiv ν v).property)
  have hs : μ = ν := by
    ext ⟨i,j⟩
    simp only [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,
      ← μ.colLens_getD j,hm,YoungDiagram.colLens_getD]
  subst ν
  obtain rfl := (unitaryEquiv μ).injective (Subtype.ext he)
  rfl

end PUP

/-- The index set of Theorem 12.5, with the cover fixed and good parity. -/
def pupFixed {cv : Bool} {xs : DualPart} (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x)
    (hg : Good cv xs) (pq : Signs) (u : UnitFixed (diagram xs hs) pq) : PUP :=
  ⟨diagram xs hs,cv,u.val,by rwa [show (diagram xs hs).colLens = xs from
    YoungDiagram.colLens_ofColLens hp]⟩

theorem thm_12_5_indices {cv : Bool} {xs : DualPart} (hs : xs.SortedGE)
    (hp : ∀ x ∈ xs, 0 < x) (hg : Good cv xs) (pq : Signs) :
    Function.Injective (fun u ↦ (pupFixed hs hp hg pq u).tower) ∧
      Nat.card (UnitFixed (diagram xs hs) pq) = unitaryCount cv xs pq := by
  constructor
  · intro u v he
    have h := PUP.tower_injective he
    exact Subtype.ext (Subtype.ext (congrArg (fun t ↦ t.u.val) h))
  · rw [unitaryCount,unitary_good hs hg,goodCount hs hp]

/-- Construction, Example 12.4, including the remaining descent steps. -/
theorem example_12_4 :
    levels false [(1,1),(1,1),(0,1)] =
      [(false,(4,5)),(true,(2,2)),(false,(0,1)),(true,(0,0))] := by decide +kernel

end BMSZ.TypeA
