import CombUnipotent.Theory.GoodIntegralCompactDirections

/-! # The derivative graph in the product of compact function spaces -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

namespace CompactJet

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {D : Set (ℝ → K)} {P : Subgroup K} {χ : P →* ℂ}

/-- The coordinate indexed by the empty word is the function.
Prepending a direction differentiates the current coordinate along
right multiplication at every point. -/
def graph (D : Set (ℝ → K)) (P : Subgroup K) (χ : P →* ℂ) :
    Submodule ℂ (List ↥D → C(K,ℂ)) where
  carrier := {z |
    (∀ p : P, ∀ a : K, z [] (p.val*a) = χ p * z [] a) ∧
    ∀ w (d : D) (a : K), HasDerivAt (fun t ↦ z w (a*d.val t)) (z (d::w) a) 0}
  zero_mem' := ⟨fun p a ↦ by simp,fun w d a ↦ hasDerivAt_const (0:ℝ) (0:ℂ)⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨fun p a ↦ ?_,fun w d a ↦ (hx.2 w d a).add (hy.2 w d a)⟩
    change x [] _ + y [] _ = χ p * (x [] a + y [] a)
    rw [hx.1,hy.1,mul_add]
  smul_mem' := by
    intro c x hx
    refine ⟨fun p a ↦ ?_,fun w d a ↦ (hx.2 w d a).const_mul c⟩
    change c * x [] _ = χ p * (c * x [] a)
    rw [hx.1,mul_left_comm]

omit [IsTopologicalGroup K] in
theorem order (z : graph D P χ) (w : List ↥D) (n : ℕ) :
    Extension.order D (z.val w) n := by
  induction n generalizing w with
  | zero => exact (z.val w).continuous
  | succ n ih =>
    refine ⟨(z.val w).continuous,fun d hd ↦ ?_⟩
    exact ⟨_,ih (⟨d,hd⟩::w),z.prop.2 w ⟨d,hd⟩⟩

/-- The restriction to the coordinate at the empty word. -/
def read (D : Set (ℝ → K)) (P : Subgroup K) (χ : P →* ℂ) :
    graph D P χ →L[ℂ] C(K,ℂ) where
  toFun z := z.val []
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply []).comp continuous_subtypeVal

omit [IsTopologicalGroup K] in
theorem injective : Function.Injective (read D P χ) := by
  intro x y h
  apply Subtype.ext
  funext w
  induction w with
  | nil => exact h
  | cons d w ih =>
    ext a
    have ht := x.prop.2 w d a
    rw [ih] at ht
    exact ht.unique (y.prop.2 w d a)

end CompactJet

end Directional

end BMSZ.Theory.GoodIntegral
