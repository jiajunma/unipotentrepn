import CombUnipotent.Theory.InductionCoherent

/-! # Pass from the Langlands standard character formula to Counting (9.5) -/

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

/-- Grothendieck groups in the fixed infinitesimal characters. The two
maps are normalized induction at those characters. Their values are
specified on evaluations of standard families only, which may be
reducible, virtual, or zero. -/
structure EvaluationData (s : Standards P) where
  X : Type
  [add : AddCommGroup X]
  [mod : Module ℂ X]
  ev : s.V →ₗ[ℂ] X
  onto : Function.Surjective ev
  first : X →ₗ[ℂ] (P.U → ℂ)
  full : (X ⊗[ℂ] (P.R → ℂ)) →ₗ[ℂ] (P.S → ℂ)
  bad_std : ∀ i, first (ev (s.linear i)) = P.b.ev (s.small i)
  full_std : ∀ i j, full (ev (s.linear i) ⊗ₜ[ℂ] P.g.ev (s.good j)) =
    P.t.ev (s.target (s.matchAt i j).directLabel)

attribute [instance] EvaluationData.add EvaluationData.mod

namespace EvaluationData
variable (e : EvaluationData s)

theorem bad : e.first.comp e.ev = P.b.ev.comp s.first := by
  apply s.linear.ext
  intro i
  rw [LinearMap.comp_apply,LinearMap.comp_apply,s.first_std,e.bad_std]

theorem direct :
    e.full.comp (TensorProduct.map e.ev P.g.ev) = P.t.ev.comp s.direct := by
  apply (s.linear.tensorProduct s.good).ext
  rintro ⟨i,j⟩
  rw [Basis.tensorProduct_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    TensorProduct.map_tmul,s.direct_std,e.full_std]

theorem on_values (x : s.V) (y : P.good.V) :
    e.full (e.ev x ⊗ₜ[ℂ] P.g.ev y) = P.wall (e.first (e.ev x) ⊗ₜ[ℂ] P.g.ev y) := by
  have h := LinearMap.congr_fun e.direct (x ⊗ₜ[ℂ] y)
  have k := LinearMap.congr_fun e.bad x
  simp only [LinearMap.comp_apply,TensorProduct.map_tmul,s.tmul] at h k
  rw [h,k]
  have t := P.product.commutes P.t P.inc (s.first x ⊗ₜ[ℂ] y)
  change P.wall (TensorProduct.map P.b.ev P.g.ev _) = _ at t
  rw [TensorProduct.map_tmul] at t
  exact t.symm

/-- Equality on the ambient groups. No orbit cut is built into the statement. -/
theorem eq_9_5 :
    e.full = P.wall.comp (TensorProduct.map e.first LinearMap.id) := by
  apply TensorProduct.ext'
  intro x y
  obtain ⟨x,rfl⟩ := e.onto x
  obtain ⟨y,rfl⟩ := P.g.onto y
  rw [LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,e.on_values]

theorem tmul (x : e.X) (y : P.R → ℂ) :
    e.full (x ⊗ₜ[ℂ] y) = P.wall (e.first x ⊗ₜ[ℂ] y) := by
  rw [e.eq_9_5,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply]

end EvaluationData

end Langlands

end BMSZ.Theory
