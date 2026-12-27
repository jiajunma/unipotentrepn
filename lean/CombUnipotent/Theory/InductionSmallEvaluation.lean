import CombUnipotent.Theory.InductionWallSquare

/-! # Construct the full evaluation map on the singular block from small induction -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation Module
open scoped TensorProduct
namespace Langlands
variable {P : WallProduct} {s : Standards P}

/-- Only the evaluation and the small induction map. There is no
map for full induction at the singular parameter in these data. -/
structure SmallEvaluation (s : Standards P) where
  X : Type
  [add : AddCommGroup X]
  [mod : Module ℂ X]
  ev : s.V →ₗ[ℂ] X
  onto : Function.Surjective ev
  first : X →ₗ[ℂ] (P.U → ℂ)
  standard : ∀ i, first (ev (s.linear i)) = P.b.ev (s.small i)

attribute [instance] SmallEvaluation.add SmallEvaluation.mod

namespace SmallEvaluation
variable (e : SmallEvaluation s)

def map : (e.X ⊗[ℂ] (P.R → ℂ)) →ₗ[ℂ] (P.S → ℂ) :=
  P.wall.comp (TensorProduct.map e.first LinearMap.id)

theorem standard_full (i : s.I) (j : s.J) :
    e.map (e.ev (s.linear i) ⊗ₜ[ℂ] P.g.ev (s.good j)) =
      P.t.ev (s.target (s.matchAt i j).directLabel) := by
  have u := P.product.commutes P.t P.inc (s.small i ⊗ₜ[ℂ] s.good j)
  change P.wall (TensorProduct.map P.b.ev P.g.ev _) = _ at u
  rw [TensorProduct.map_tmul,s.inclusion] at u
  rw [map,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
    e.standard,(s.matchAt i j).equal]
  exact u

def extend : EvaluationData s where
  X := e.X
  ev := e.ev
  onto := e.onto
  first := e.first
  full := e.map
  bad_std := e.standard
  full_std := e.standard_full

theorem unique (u : (e.X ⊗[ℂ] (P.R → ℂ)) →ₗ[ℂ] (P.S → ℂ))
    (h : ∀ i j, u (e.ev (s.linear i) ⊗ₜ[ℂ] P.g.ev (s.good j)) =
      P.t.ev (s.target (s.matchAt i j).directLabel)) :
    u = e.map := by
  let a : EvaluationData s := { e.extend with full := u, full_std := h }
  exact a.eq_9_5

end SmallEvaluation
end Langlands

end BMSZ.Theory
