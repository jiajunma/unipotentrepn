import CombUnipotent.Theory.GoodIntegralAverageBundle
import CombUnipotent.Theory.GoodIntegralCompactGraphClosed
import CombUnipotent.Theory.GoodIntegralCompactGraphFull

/-! # A graph of weak derivatives of vector-valued sections on the group -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional.VectorGraph

variable {H E : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  {D : Set (ℝ → H)} {S : Subgroup H} {θ : S → ℂ}

/-- A pointwise section and all its derivatives in the finite list of
directions. The transformation law is imposed at the empty word. -/
def graph (E : Type) [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [PolynormableSpace ℂ E]
    (D : Set (ℝ → H)) (S : Subgroup H) (θ : S → ℂ) :
    Submodule ℂ (List ↥D → C(H,E)) where
  carrier := {z |
    (∀ s y, θ s • z [] (S.subtype s⁻¹ * y) = z [] y) ∧
    ∀ w (d : D) (l : E →L[ℂ] ℂ) (y : H),
      HasDerivAt (fun t ↦ l (z w (y * d.val t))) (l (z (d::w) y)) 0}
  zero_mem' := by
    refine ⟨fun s y ↦ by simp,fun w d l y ↦ ?_⟩
    change HasDerivAt (fun _ : ℝ ↦ l 0) (l 0) 0
    rw [map_zero]
    exact hasDerivAt_const _ _
  add_mem' := by
    intro x y hx hy
    refine ⟨fun s z ↦ ?_,fun w d l z ↦ ?_⟩
    · change θ s • (x [] _ + y [] _) = x [] z + y [] z
      rw [smul_add,hx.1,hy.1]
    · change HasDerivAt (fun t ↦ l (x w _ + y w _)) (l (x (d::w) z + y (d::w) z)) 0
      simp only [map_add]
      exact (hx.2 w d l z).add (hy.2 w d l z)
  smul_mem' := by
    intro c x hx
    refine ⟨fun s y ↦ ?_,fun w d l y ↦ ?_⟩
    · change θ s • c • x [] _ = c • x [] y
      rw [smul_comm,hx.1]
    · change HasDerivAt (fun t ↦ l (c • x w _)) (l (c • x (d::w) y)) 0
      simp only [map_smul,smul_eq_mul]
      exact (hx.2 w d l y).const_mul c

omit [IsTopologicalGroup H] [T2Space E] in
theorem order (z : graph E D S θ) (w : List ↥D) (l : E →L[ℂ] ℂ) (n : ℕ) :
    Extension.order D (fun y ↦ l (z.val w y)) n := by
  induction n generalizing w with
  | zero => exact l.continuous.comp (z.val w).continuous
  | succ n ih =>
    exact ⟨l.continuous.comp (z.val w).continuous,fun d hd ↦
      ⟨_,ih (⟨d,hd⟩::w),z.prop.2 w ⟨d,hd⟩ l⟩⟩

omit [IsTopologicalGroup H] in
theorem separate (x y : graph E D S θ) (h : ∀ a, x.val [] a = y.val [] a) : x = y := by
  have := SectionTen.Moment.separating (X := E)
  apply Subtype.ext
  funext w
  induction w with
  | nil => exact ContinuousMap.ext h
  | cons d w ih =>
    apply ContinuousMap.ext
    intro a
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro l
    have hx := x.prop.2 w d l a
    rw [ih] at hx
    exact hx.unique (y.prop.2 w d l a)

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
