import CombUnipotent.Theory.GoodIntegralSchwartzTranslations
import CombUnipotent.Theory.GoodIntegralCompactGraphClosed

/-! # The weighted graph of right derivatives on the inverse group coordinate -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r : G → ℝ} {D : Set (ℝ → G)}

/-- The empty word at weight zero is the function in inverse coordinates.
Right differentiation there computes the derivatives of left translates
of the original function. The integer index records the power of the
height, without taking derivatives of the height itself. -/
def jets (r : G → ℝ) (D : Set (ℝ → G)) :
    Submodule ℂ (List ↥D → ℕ → G →ᵇ ℂ) where
  carrier := {z |
    (∀ w n a, z w n a = (r a⁻¹ : ℂ)^n * z w 0 a) ∧
    ∀ w (d : D) (a : G), HasDerivAt (fun t ↦ z w 0 (a*d.val t)) (z (d::w) 0 a) 0}
  zero_mem' := ⟨fun w n a ↦ by simp,fun w d a ↦ hasDerivAt_const (0:ℝ) (0:ℂ)⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨fun w n a ↦ ?_,fun w d a ↦ (hx.2 w d a).add (hy.2 w d a)⟩
    change x w n a + y w n a = _ * (x w 0 a + y w 0 a)
    rw [hx.1 w n a,hy.1 w n a,mul_add]
  smul_mem' := by
    intro c x hx
    refine ⟨fun w n a ↦ ?_,fun w d a ↦ (hx.2 w d a).const_mul c⟩
    change c * x w n a = _ * (c * x w 0 a)
    rw [hx.1 w n a,mul_left_comm]

def read (r : G → ℝ) (D : Set (ℝ → G)) (g : G) :
    jets r D →L[ℂ] ℂ where
  toFun z := z.val [] 0 g⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (BoundedContinuousFunction.evalCLM ℂ g⁻¹).continuous.comp
    ((continuous_apply 0).comp ((continuous_apply []).comp continuous_subtypeVal))

omit [IsTopologicalGroup G] in
theorem separates (x y : jets r D) (h : ∀ g, read r D g x = read r D g y) : x = y := by
  have e (w : List ↥D) : x.val w 0 = y.val w 0 := by
    induction w with
    | nil =>
      ext a
      have ht : x.val [] 0 (a⁻¹)⁻¹ = y.val [] 0 (a⁻¹)⁻¹ := h a⁻¹
      rwa [inv_inv] at ht
    | cons d w ih =>
      ext a
      have ht := x.prop.2 w d a
      rw [ih] at ht
      exact ht.unique (y.prop.2 w d a)
  apply Subtype.ext
  funext w n
  ext a
  rw [x.prop.1 w n a,y.prop.1 w n a,e w]

omit [IsTopologicalGroup G] in
theorem order (z : jets r D) (w : List ↥D) (n : ℕ) :
    Extension.order D (z.val w 0) n := by
  induction n generalizing w with
  | zero => exact (z.val w 0).continuous
  | succ n ih =>
    refine ⟨(z.val w 0).continuous,fun d hd ↦ ?_⟩
    exact ⟨_,ih (⟨d,hd⟩::w),z.prop.2 w ⟨d,hd⟩⟩

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
