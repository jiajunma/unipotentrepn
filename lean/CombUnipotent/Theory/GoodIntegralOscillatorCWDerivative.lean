import CombUnipotent.Theory.GoodIntegralOscillatorCWLines

/-! # Infinitesimal actions on twists and binary products -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms

namespace CW

variable {R : ClassicalGroup} {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {π : R.G →* (X →L[ℂ] X)} {σ : R.G →* (Y →L[ℂ] Y)}

open Moment

variable {V J : Type} [AddCommGroup V] [Module ℂ V]
  {P : Moment.Paths V R.G J} (hp : ∀ i, Direction (P.line i))

include hp in
theorem twist_diff [ContinuousSMul ℂ X] (χ : UnitaryCharacter R.G)
    (A : Differential P π) : Nonempty (Differential P (χ.twist π)) := by
  let a i := deriv (χ.val ∘ P.line i) 0
  refine ⟨⟨fun i ↦ a i • LinearMap.id + A.atLine i,?_⟩⟩
  intro i x L
  have h := hp i
  have ht := (OneParam.differentiable (χ.val ∘ P.line i) (χ.cont.comp h.cont)
    (by rw [Function.comp_apply,h.zero,map_one])
    (by intro x y; rw [Function.comp_apply,h.add,map_mul]; rfl) 0).hasDerivAt
  change HasDerivAt (fun t ↦ L (χ.val (P.line i t) • π (P.line i t) x))
    (L (a i • x + A.atLine i x)) 0
  simp only [map_smul,smul_eq_mul,map_add]
  simpa only [a,Function.comp_apply,h.zero,map_one,one_mul,one_apply_eq_self] using!
    ht.mul (A.deriv i x L)

theorem pair_diff (A : Differential P π) (B : Differential P σ) :
    Nonempty (Differential P (product π σ)) := by
  refine ⟨⟨fun i ↦ (A.atLine i).prodMap (B.atLine i),?_⟩⟩
  intro i x L
  let a := L.comp (ContinuousLinearMap.inl ℂ X Y)
  let b := L.comp (ContinuousLinearMap.inr ℂ X Y)
  have h (z : X × Y) : L z = a z.1 + b z.2 := by
    simp only [a,b,ContinuousLinearMap.comp_apply,← map_add]
    simp
  simp only [h]
  exact (A.deriv i x.1 a).fun_add (B.deriv i x.2 b)

end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
