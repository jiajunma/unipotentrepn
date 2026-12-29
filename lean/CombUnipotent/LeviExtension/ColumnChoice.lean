import CombUnipotent.LeviExtension.ColumnChart
import CombUnipotent.LeviExtension.ColumnAdjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Choosing the minor from generation at the semisimple symbol -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Columns
open Polynomial Matrix Module

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem choose_minor (B : Matrix ι κ ℂ) (h : Submodule.span ℂ (Set.range B.col) = ⊤) :
    ∃ a : ι → κ, Function.Injective a ∧ (B.submatrix id a).det ≠ 0 := by
  obtain ⟨τ,f,hf,hs,hl⟩ := exists_linearIndependent' ℂ B.col
  let b := Basis.mk hl (hs.trans h).ge
  let e : ι ≃ τ := (Pi.basisFun ℂ ι).indexEquiv b
  refine ⟨f ∘ e,hf.comp e.injective,?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit,
    Matrix.mulVec_injective_iff]
  exact hl.comp e e.injective

variable {Y : Type} [AddCommGroup Y] [Module Scalars Y]

theorem clear_graded {r : ι → ℕ} {d : κ → ℕ} {F : Matrix ι κ Plane}
    (h : Graded r d F)
    (h0 : Submodule.span ℂ (Set.range (F.map (MvPolynomial.eval ![0,1])).col) = ⊤)
    (A : Submodule Scalars Y) (v : ι → Y)
    (cols : ∀ j, (∑ i, coeffMap (atFibre (F i j)) • v i) ∈ A) :
    ∃ n : ℕ, ∀ i, parameter ^ n • v i ∈ A := by
  obtain ⟨a,_,ha⟩ := choose_minor _ h0
  let B := F.submatrix id a
  have hb : Graded r (d ∘ a) B := fun i j ↦ h i (a j)
  refine clear_columns (scaled_of_graded hb) ?_ A v (fun j ↦ cols (a j))
  have he : (evalRingHom 0).mapMatrix (atSymbol.mapMatrix B) =
      (F.map (MvPolynomial.eval ![0,1])).submatrix id a := by
    ext i j
    exact eval_symbol (B i j) 0
  change evalRingHom 0 _ ≠ _
  rwa [RingHom.map_det,he]

end BMSZ.Theory.LeviExtension.Columns
