import CombUnipotent.CountingProof.RawCount

/-! # Sizes of the independent bad paintings

For C,D the two independent choices give exactly the square of the GL
count. For B,M the uncorrected set is parametrized by two successive
strip deletions on the left diagram.
-/

namespace BMSZ.Counting.Bad
open Analysis (Kind)
open Orbit TypeA
variable {μ : YoungDiagram} {s : Kind}

private theorem even_halves (h : Uniform μ s) (ho : odd s = false) :
    half μ true = half μ false := by
  ext ⟨i,j⟩
  have hh := h j
  rw [ho,Bool.toNat_false] at hh
  simp only [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,left_col,right_col]
  omega

/-- Both alphabets with just one additional letter give the same strip data. -/
def bottomEquiv (μ : YoungDiagram) : Levels μ false true ≃ Levels μ true false where
  toFun x := ⟨x.z,μ.colLen,x.downZ,fun _ _ h ↦ μ.colLen_anti _ _ h,fun j ↦ by
    have hh := x.col j
    simp only [Bool.toNat_false,Bool.toNat_true] at hh ⊢
    omega⟩
  invFun y := ⟨y.z,y.z,y.downZ,y.downZ,fun j ↦ by
    have hh := y.col j
    simp only [Bool.toNat_false,Bool.toNat_true] at hh ⊢
    omega⟩
  left_inv x := by
    refine Levels.ext rfl ?_
    funext j
    have hh := x.col j
    change x.z j = x.u j
    simp only [Bool.toNat_false] at hh
    omega
  right_inv y := by
    refine Levels.ext rfl ?_
    funext j
    have hh := y.col j
    change μ.colLen j = y.u j
    simp only [Bool.toNat_false] at hh
    omega

private theorem bottom_unique (x y : Ink μ true false) (he : x.read.z = y.read.z) : x = y := by
  apply (inkEquiv μ true false).injective
  change x.read = y.read
  refine Levels.ext he ?_
  funext j
  have hx := x.read.col j
  have hy := y.read.col j
  simp only [Bool.toNat_false] at hx hy
  omega

private theorem pair_match (h : Uniform μ s) (ho : odd s = false) (hf : free s = true) :
    ∃ e : Ink (half μ true) (odd s) (free s) ≃ Ink (half μ false) (rightC s) false,
      ∀ x y, (Ink.read x).z = (Ink.read y).z ↔ e x = y := by
  rw [rightC,hf,ho,even_halves h ho]
  let ν := half μ false
  let e := (inkEquiv ν false true).trans ((bottomEquiv ν).trans (inkEquiv ν true false).symm)
  refine ⟨e,?_⟩
  intro x y
  have he : (e x).read.z = x.read.z := by
    change ((bottomEquiv ν x.read).draw).read.z = _
    rw [Levels.read_draw]
    rfl
  rw [← he]
  exact ⟨bottom_unique _ _,fun eq ↦ by rw [eq]⟩

theorem raw_square (h : Uniform μ s) (ho : odd s = false) (hf : free s = true) :
    Nat.card (Raw μ s) = Nat.card (PAP μ s) ^ 2 := by
  obtain ⟨e,he⟩ := pair_match h ho hf
  let f : Paint μ s ≃ Ink (half μ true) (odd s) (free s) :=
    { toFun := fun t ↦ t.val.1
      invFun := fun x ↦ ⟨(x,e x),(common_iff _).mpr ((he _ _).mpr rfl)⟩
      left_inv := fun t ↦ Subtype.ext (Prod.ext rfl ((he _ _).mp ((common_iff _).mp t.property)))
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr (glEquiv h),Nat.card_congr f,Nat.card_prod,
    ← Nat.card_congr e,pow_two]

/-- With alphabet dot, c, d, erasing d and then c gives two independent
successive strips, starting from the left half. -/
def twoStrips (ν : YoungDiagram) :
    Levels ν true true ≃ Σ k : Keep ν true, Keep (strip k).val true where
  toFun x :=
    let k : Keep ν true := ⟨x.u,x.downU,fun j ↦ (x.col j).2.2⟩
    ⟨k,x.z,x.downZ,fun j ↦ by rw [strip_col]; exact ⟨(x.col j).1,(x.col j).2.1⟩⟩
  invFun y :=
    ⟨y.2.v,y.1.v,y.2.anti,y.1.anti,fun j ↦ by
      have h := y.2.col j
      rw [strip_col] at h
      exact ⟨h.1,h.2,y.1.col j⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem dots_only (x : Ink μ false false) : x = (dots μ false false).draw := by
  suffices he : x.read = dots μ false false by rw [← he,Ink.draw_read]
  refine Levels.ext ?_ ?_ <;> funext j <;> have hh := x.read.col j <;>
    simp only [dots,Bool.toNat_false] at hh ⊢ <;> omega

def ordinaryOddEquiv (μ : YoungDiagram) (ho : odd s = true) (hf : free s = true) :
    Raw μ s ≃ Σ k : Keep (half μ true) true, Keep (strip k).val true := by
  unfold Raw
  rw [rightC,hf,ho]
  let e := (inkEquiv (half μ true) true true).trans (twoStrips (half μ true))
  exact ⟨fun x ↦ e x.1,fun y ↦ (e.symm y,(dots _ false false).draw),
    fun x ↦ Prod.ext (e.symm_apply_apply _) (dots_only x.2).symm,fun y ↦ e.apply_symm_apply y⟩

/-- Sum over the first deletion, weighting the remaining shape by its strip count. -/
theorem raw_sum (μ : YoungDiagram) (ho : odd s = true) (hf : free s = true) :
    letI : Finite (Keep (half μ true) true) := Finite.of_equiv (AR (half μ true))
      ((realStrip _).trans (stripEquiv rfl).symm)
    letI := Fintype.ofFinite (Keep (half μ true) true)
    Nat.card (Raw μ s) =
      ∑ k : Keep (half μ true) true, Nat.card (AR (strip k).val) := by
  let _ : Finite (Keep (half μ true) true) := Finite.of_equiv (AR (half μ true))
    ((realStrip _).trans (stripEquiv rfl).symm)
  let _ := Fintype.ofFinite (Keep (half μ true) true)
  let _ (k : Keep (half μ true) true) : Finite (Keep (strip k).val true) :=
    Finite.of_equiv (AR (strip k).val) ((realStrip _).trans (stripEquiv rfl).symm)
  let _ (k : Keep (half μ true) true) := Fintype.ofFinite (Keep (strip k).val true)
  rw [Nat.card_congr (ordinaryOddEquiv μ ho hf),Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((stripEquiv rfl).trans (realStrip _).symm)

end BMSZ.Counting.Bad
