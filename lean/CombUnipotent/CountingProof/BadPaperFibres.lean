import CombUnipotent.CountingProof.BadPaperGL

/-! # Counting Lemma 9.2, the exact fibres before matching the dots

Fixing the bottom d's fixes the left shape after deleting d. Remaining
choices are precisely the two independent strips of c's on that shape
and on the right diagram, each subject to its own alphabet.
-/

namespace BMSZ.Counting.Bad
open Analysis (Kind)
open Orbit TypeA TypeA.Paper
variable {μ : YoungDiagram} {s : Kind}

private def twoLayers (μ : YoungDiagram) (c d : Bool) :
    Levels μ c d ≃ Σ k : Keep μ d, Keep (strip k).val c where
  toFun x :=
    let k : Keep μ d := ⟨x.u,x.downU,fun j ↦ (x.col j).2.2⟩
    ⟨k,x.z,x.downZ,fun j ↦ by rw [strip_col]; exact ⟨(x.col j).1,(x.col j).2.1⟩⟩
  invFun y := ⟨y.2.v,y.1.v,y.2.anti,y.1.anti,fun j ↦ by
    have h := y.2.col j
    rw [strip_col] at h
    exact ⟨h.1,h.2,y.1.col j⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def oneLayer (μ : YoungDiagram) (c : Bool) : Levels μ c false ≃ Keep μ c where
  toFun x := ⟨x.z,x.downZ,fun j ↦ by
    have h := x.col j
    simp only [Bool.toNat_false] at h
    omega⟩
  invFun k := ⟨k.v,μ.colLen,k.anti,fun _ _ h ↦ μ.colLen_anti _ _ h,
    fun j ↦ ⟨(k.col j).1,(k.col j).2,le_rfl,le_rfl⟩⟩
  left_inv x := by
    refine Levels.ext rfl ?_
    funext j
    change μ.colLen j = x.u j
    have h := x.col j
    simp only [Bool.toNat_false] at h
    omega
  right_inv _ := rfl

abbrev Residual (μ : YoungDiagram) (s : Kind) (k : Keep (half μ true) (free s)) :=
  Keep (strip k).val (odd s) × Keep (half μ false) (rightC s)

def printedStrips (μ : YoungDiagram) (s : Kind) :
    Printed μ s ≃ Σ k : Keep (half μ true) (free s), Residual μ s k :=
  let l := (inkEquiv (half μ true) (odd s) (free s)).trans (twoLayers _ _ _)
  let r := (inkEquiv (half μ false) (rightC s) false).trans (oneLayer _ _)
  ((printedEquiv μ s).trans (Equiv.prodCongr l r)).trans
    { toFun := fun t ↦ ⟨t.1.1,t.1.2,t.2⟩
      invFun := fun x ↦ (⟨x.1,x.2.1⟩,x.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem printedStrips_fst (x : Printed μ s) :
    (printedStrips μ s x).1 = firstStrip x := rfl

private def fixedFirst {A : Type} (B : A → Type) (k : A) :
    {y : Σ a : A, B a // y.1 = k} ≃ B k where
  toFun y := y.property ▸ y.val.2
  invFun x := ⟨⟨k,x⟩,rfl⟩
  left_inv := by rintro ⟨⟨a,b⟩,rfl⟩; rfl
  right_inv _ := rfl

/-- The shape determined by a prescribed GL painting, before deleting c. -/
noncomputable def remaining (h : Uniform μ s) (g : PAPGL (quaternionic s) μ) :=
  firstStrip ((correctedGL h).symm g).val

noncomputable def fibreEquiv (h : Uniform μ s) (g : PAPGL (quaternionic s) μ) :
    {x : Printed μ s // printedGL h x = g} ≃ Residual μ s (remaining h g) := by
  refine ((printedStrips μ s).subtypeEquiv ?_).trans (fixedFirst _ _)
  intro x
  rw [printedStrips_fst,remaining,← printedGL_eq_iff h,printedGL_val,Equiv.apply_symm_apply]

private theorem keep_false (μ : YoungDiagram) : Nat.card (Keep μ false) = 1 := by
  let e : Keep μ false ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨μ.colLen,fun _ _ h ↦ μ.colLen_anti _ _ h,fun _ ↦ ⟨le_rfl,le_rfl⟩⟩
      left_inv := by
        intro k
        apply Keep.ext
        funext j
        change μ.colLen j = k.v j
        have h := k.col j
        simp only [Bool.toNat_false] at h
        omega
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_unit]

private theorem keep_true (μ : YoungDiagram) :
    Nat.card (Keep μ true) = Nat.card (PAPGL false μ) :=
  Nat.card_congr (((stripEquiv rfl).trans (realStrip _).symm).trans (papReal _).symm)

theorem fibre_count (h : Uniform μ s) (g : PAPGL (quaternionic s) μ) :
    Nat.card {x : Printed μ s // printedGL h x = g} =
    if odd s then Nat.card (PAPGL false (strip (remaining h g)).val)
    else if free s then Nat.card (PAPGL false (half μ false)) else 1 := by
  rw [Nat.card_congr (fibreEquiv h g),Nat.card_prod]
  cases ho : odd s <;> rcases Bool.eq_false_or_eq_true (free s) with hf|hf <;>
    simp [rightC,ho,hf,keep_false,keep_true]

theorem bottom_fibre_count (h : Uniform μ s) (hf : free s = true)
    (g : PAPGL (quaternionic s) μ) :
    Nat.card {x : Printed μ s // BottomRelation x g} =
      Nat.card (PAPGL false (if odd s then (strip (remaining h g)).val else half μ false)) := by
  simp only [bottomRelation_iff h hf]
  rw [fibre_count h]
  split
  · rfl
  · simp

theorem bottom_product (h : Uniform μ s) (hf : free s = true)
    (g : PAPGL (quaternionic s) μ) :
    let ν := if odd s then (strip (remaining h g)).val else half μ false
    Nat.card {x : Printed μ s // BottomRelation x g} =
      ∏ i : Fin (ν.colLen 0), (multiplicity ν i + 1) := by
  rw [bottom_fibre_count h hf,Nat.card_congr (papReal _),card_real]

private theorem real_singleton (μ : YoungDiagram) :
    Nat.card (PAPGL false μ) = 1 ↔ μ = ⊥ := by
  rw [← keep_true,Nat.card_eq_one_iff_unique,empty_iff_cols]
  let a : Keep μ true := ⟨μ.colLen,fun _ _ h ↦ μ.colLen_anti _ _ h,
    fun _ ↦ ⟨le_rfl,Nat.le_add_right _ _⟩⟩
  let b : Keep μ true := ⟨fun j ↦ μ.colLen j - 1,
    fun _ _ h ↦ Nat.sub_le_sub_right (μ.colLen_anti _ _ h) _,fun _ ↦ by simp; omega⟩
  constructor
  · rintro ⟨hi,_⟩ j
    have he : μ.colLen j = μ.colLen j - 1 := congrArg (fun k ↦ k.v j) (hi.elim a b)
    omega
  · intro he
    refine ⟨⟨fun x y ↦ Keep.ext ?_⟩,⟨a⟩⟩
    funext j
    have hx := (x.col j).1
    have hy := (y.col j).1
    rw [he] at hx hy
    omega

theorem remaining_d (h : Uniform μ s) (hf : free s = true)
    (g : PAPGL (quaternionic s) μ) (j : ℕ) (hj : 0 < μ.colLen j) :
    (remaining h g).v j < (half μ true).colLen j ↔ g.val (bottomBox μ j hj) = .d := by
  let y := (correctedGL h).symm g
  have hy : BottomRelation y.val g :=
    (bottomRelation_iff h hf _ _).mpr ((printedGL_val h y).trans (Equiv.apply_symm_apply _ _))
  rw [← hy j hj,← extend_bottom y.val.1.val j (left_pos j hj)]
  exact ((printedEquiv μ s y.val).1.bottom).symm

/-- A prescribed sign profile has only one preimage, without adding the dot
condition, precisely when every actual column has height one and ends in d. -/
theorem bottom_singleton_iff (h : Uniform μ s) (hf : free s = true)
    (g : PAPGL (quaternionic s) μ) :
    Nat.card {x : Printed μ s // BottomRelation x g} = 1 ↔
      ∀ j (hj : 0 < μ.colLen j), μ.colLen j = 1 ∧ g.val (bottomBox μ j hj) = .d := by
  rw [bottom_fibre_count h hf,real_singleton,empty_iff_cols]
  constructor
  · intro he j hj
    have hp := h j
    have hk := (remaining h g).col j
    have hz := he j
    rw [← remaining_d h hf g j hj]
    cases ho : odd s <;>
      simp only [ho,hf,Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,
        ite_false,ite_true,strip_col,left_col,right_col] at hp hk hz ⊢ <;> omega
  · intro he j
    have hp := h j
    have hk := (remaining h g).col j
    have hd := fun hj ↦ (remaining_d h hf g j hj).mpr (he j hj).2
    have ht := fun hj ↦ (he j hj).1
    cases ho : odd s <;>
      simp only [ho,hf,Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,
        ite_false,ite_true,strip_col,left_col,right_col] at hp hk hd ⊢ <;>
      by_cases hj : 0 < μ.colLen j
    all_goals omega

end BMSZ.Counting.Bad
