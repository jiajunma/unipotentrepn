import CombUnipotent.MYD.NaiveDescent

/-!
# Uniqueness in Lemma 3.7

The paper specifies only the higher letters r,c,d and the shapes.
For a fixed type these data also determine every dot and every s.
-/

namespace PBP
namespace Redistribute

variable {U V : PaintedYoungDiagram} {x y : DRCSymbol} {i j : ℕ}

/-- Identify the two low symbols and leave each of r,c,d unchanged. -/
def eraseS (x : DRCSymbol) := if x = .s then DRCSymbol.dot else x

theorem eraseS_iff :
    eraseS x = eraseS y ↔ (x.layerOrd ≤ 1 ∧ y.layerOrd ≤ 1) ∨ x = y := by
  cases x <;> cases y <;> decide

theorem eraseS_low (h : x.layerOrd ≤ 1) : eraseS x = .dot := by
  cases x <;> first | rfl | contradiction

theorem eraseS_crop (h : U.layerMonotone) (i j : ℕ) :
    eraseS ((crop U).paint i j) = eraseS (U.paint i (j+1)) := by
  simp only [crop]
  split
  · rename_i hl
    exact (eraseS_low ((low h).mp hl).2).symm
  · rfl

theorem eraseS_refill (h : Source U V) (i j : ℕ) :
    eraseS ((refill U V h.other).paint i j) = eraseS (V.paint i j) := by
  simp only [refill]
  split_ifs with hl hm
  · rw [(h.left_dot hl).2]
  · rw [(h.low_other.mp hm).2]; rfl
  · rfl

theorem eraseS_right (h : Source U V) (i j : ℕ) : eraseS (V.paint i j) = V.paint i j :=
  ite_eq_right (h.none i j)

theorem eraseS_left (h : Source U V) (i j : ℕ) :
    U.paint i j = if (i,j) ∈ U.shape ∧ (i,j) ∉ V.shape.cells.filter
      (fun a ↦ V.paint a.1 a.2 = .dot) ∧ eraseS (U.paint i j) = .dot then .s
      else eraseS (U.paint i j) := by
  simp only [Finset.mem_filter,YoungDiagram.mem_cells,← h.dots i j]
  by_cases hm : (i,j) ∈ U.shape
  · cases he : U.paint i j <;> simp [hm,eraseS]
  · simp [hm,U.paint_outside _ _ hm,eraseS]

theorem Source.ext {U' V' : PaintedYoungDiagram} (h : Source U V) (g : Source U' V')
    (hp : U.shape = U'.shape) (hq : V.shape = V'.shape)
    (hu : ∀ i j, eraseS (U.paint i j) = eraseS (U'.paint i j))
    (hv : ∀ i j, eraseS (V.paint i j) = eraseS (V'.paint i j)) :
    U = U' ∧ V = V' := by
  have he : V = V' := by
    apply PaintedYoungDiagram.ext' hq
    funext i j
    rw [← eraseS_right h,← eraseS_right g,hv]
  subst V'
  refine ⟨PaintedYoungDiagram.ext' hp ?_,rfl⟩
  funext i j
  exact (eraseS_left h i j).trans (by rw [hp,hu]; exact (eraseS_left g i j).symm)

end Redistribute
open Redistribute

variable {τ υ : PBP}

theorem ext_eraseS (hg : τ.γ = υ.γ) (hp : τ.P.shape = υ.P.shape)
    (hq : τ.Q.shape = υ.Q.shape)
    (hu : ∀ i j, eraseS (τ.P.paint i j) = eraseS (υ.P.paint i j))
    (hv : ∀ i j, eraseS (τ.Q.paint i j) = eraseS (υ.Q.paint i j)) : τ = υ := by
  cases he : descentSide τ.γ with
  | L =>
    obtain ⟨ha,hb⟩ := (τ.sourceL he).ext (υ.sourceL (by rw [← hg,he])) hp hq hu hv
    exact ext'' hg ha hb
  | R =>
    obtain ⟨hb,ha⟩ := (τ.sourceR he).ext (υ.sourceR (by rw [← hg,he])) hq hp hv hu
    exact ext'' hg ha hb

/-- The original conditions of Lemma 3.7, independent of how dot
and s are redistributed. The outside paint is always dot. -/
structure IsNaive (τ υ : PBP) : Prop where
  label : υ.γ = τ.nextType
  shapeP : υ.P.shape = τ.nextShapeP
  shapeQ : υ.Q.shape = τ.nextShapeQ
  left : ∀ i j, eraseS (υ.P.paint i j) =
    eraseS (τ.P.paint i (if descentSide τ.γ = .L then j+1 else j))
  right : ∀ i j, eraseS (υ.Q.paint i j) =
    eraseS (τ.Q.paint i (if descentSide τ.γ = .R then j+1 else j))

theorem isNaive (τ : PBP) : τ.IsNaive τ.naive := by
  refine ⟨τ.naive_label,τ.naive_P,τ.naive_Q,?_,?_⟩
  · intro i j
    cases he : descentSide τ.γ with
    | L => rw [naive_L _ he]; exact eraseS_crop τ.mono_P i j
    | R => rw [naive_R _ he]; exact eraseS_refill (τ.sourceR he) i j
  · intro i j
    cases he : descentSide τ.γ with
    | L => rw [naive_L _ he]; exact eraseS_refill (τ.sourceL he) i j
    | R => rw [naive_R _ he]; exact eraseS_crop τ.mono_Q i j

theorem IsNaive.unique {ρ : PBP} (h : τ.IsNaive υ) (g : τ.IsNaive ρ) : υ = ρ :=
  ext_eraseS (h.label.trans g.label.symm) (h.shapeP.trans g.shapeP.symm)
    (h.shapeQ.trans g.shapeQ.symm) (fun i j ↦ (h.left i j).trans (g.left i j).symm)
    (fun i j ↦ (h.right i j).trans (g.right i j).symm)

theorem lemma_3_7 (τ : PBP) : ∃! υ, τ.IsNaive υ :=
  ⟨τ.naive,τ.isNaive,fun _ h ↦ h.unique τ.isNaive⟩

end PBP
