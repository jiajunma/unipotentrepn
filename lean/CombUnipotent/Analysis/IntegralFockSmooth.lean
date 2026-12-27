import CombUnipotent.Analysis.IntegralFockSource
import CombUnipotent.Analysis.OpenCellClosureTensorDeriv

/-! # Weak oscillator derivatives on the full lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Analytic
open Symplectic Heisenberg MeasureTheory QuotientDual OpenCell.Closure
open scoped Classical

variable {G H D : Type*} [Group G] [Group H]
  {W X Y Z I : Type*} [AddCommGroup W] [Module ℂ W] [Fintype I]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [PolynormableSpace ℂ X]
  [AddCommGroup Z] [Module ℂ Z] [UniformSpace Z] [IsUniformAddGroup Z]
  [T2Space Z] [PolynormableSpace ℂ Z] [FirstCountableTopology Z] [CompleteSpace Z]
  {P : Paths W G I} {S : G → Z →L[ℂ] Z}

def SmoothAlong (P : Paths W G I) (S : G → Z →L[ℂ] Z) :=
  ∀ i, Smooth fun u ↦ S (P.line i u)

omit [Group G] in
theorem tensor_derivatives (X : Type*) [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
    (hs : SmoothAlong P S) :
    ∃ (B : Differential P S)
      (C : Differential P (fun g ↦ right X (S g))),
      ∀ u x y, C.act u (pureTensor x y) = pureTensor x (B.act u y) := by
  choose R _ hR using fun i ↦ (hs i).differential
  let B : Differential P S := ⟨fun i ↦ (R i 0).toLinearMap,fun i ↦ hR i 0⟩
  let C : Differential P (fun g ↦ right X (S g)) :=
    ⟨fun i ↦ (right X (R i 0)).toLinearMap,fun i ↦ right_derivative (T := fun u ↦ S (P.line i u))
      (R := R i) 0 (hR i 0)⟩
  refine ⟨B,C,fun u x y ↦ ?_⟩
  change C.act u _ = CompletedTensor.pure x (B.act u y)
  rw [Differential.act_apply,Differential.act_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact congrArg (P.coeff u i • ·) (right_pure (R i 0) x y)

variable {l : ℕ} [TopologicalSpace G] [TopologicalSpace H]
  (A : Heisenberg.Oscillator (G × H) l) (r : H →* (X →L[ℂ] X))
attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient

theorem full_derivatives (hs : SmoothAlong P (Symplectic.target A).act) :
    ∃ (B : Differential P (Symplectic.target A).act) (C : Differential P (full A r)),
      ∀ u v x, C.act u (pure A r v x) = pure A r (B.act u v) x := by
  have := separating_lift A r
  obtain ⟨B,C,hC⟩ := tensor_derivatives X hs
  let q := (Positive.Target.rel r (Symplectic.source A)).mkQL
  have he (g : G) (z : CompletedTensor X (Model l)) :
      q (right X ((Symplectic.target A).act g) z) = full A r g (q z) := rfl
  obtain ⟨E⟩ := C.exists_quotient q he (Positive.Target.rel r (Symplectic.source A)).mkQ_surjective
  refine ⟨B,E,fun u v x ↦ ?_⟩
  change E.act u (q (pureTensor x v)) = q (pureTensor x (B.act u v))
  rw [← C.intertwines_act q he E,hC]

end BMSZ.Analysis.SectionTen.Moment.Fock.Analytic
