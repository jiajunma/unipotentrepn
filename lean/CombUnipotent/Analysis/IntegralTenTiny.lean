import CombUnipotent.Analysis.IntegralTenZero
import CombUnipotent.Analysis.OpenCellInductionTensor

/-! # The full oscillator quotient of a character line in dimension zero -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}
namespace Theta
variable (T : Theta S X x)

theorem no_relations [Subsingleton A.G] : differences T.Ω T.input = ⊥ := by
  have h (g : A.G) : CompletedTensor.map (T.input g) (Symplectic.source T.Ω g) =
      ContinuousLinearMap.id ℂ _ := by
    have h₁ : Symplectic.source T.Ω 1 = ContinuousLinearMap.id ℂ _ :=
      ContinuousLinearMap.ext T.Ω.one
    rw [Subsingleton.elim g 1,map_one,h₁]
    exact CompletedTensor.map_id
  apply le_bot_iff.mp
  unfold differences relations
  apply Submodule.topologicalClosure_minimal _ _ isClosed_singleton
  refine Submodule.span_le.mpr ?_
  rintro z ⟨g,x,rfl⟩
  dsimp only
  rw [h,ContinuousLinearMap.id_apply,sub_self]
  exact zero_mem _

theorem tiny [Subsingleton A.G] (hz : S.sig.dim = 0) (L : Line X) :
    Nonempty (T.space ≃L[ℂ] ℂ) := by
  have ht : Nonempty (Model T.l ≃L[ℂ] ℂ) := by rw [T.zero_variables hz]; exact model_zero
  obtain ⟨e⟩ := ht
  let M := (LinearMap.mul ℂ ℂ).compl₁₂ L.coord.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap
  obtain ⟨f,hf⟩ := OpenCell.Induction.extend M
    ((L.coord.continuous.comp continuous_fst).mul (e.continuous.comp continuous_snd))
  let N := differences T.Ω T.input
  let u := L.coord.symm 1
  let v := e.symm 1
  let w := pureTensor u v
  have h₀ : f w = 1 := by
    change f (pureTensor u v) = 1
    rw [hf]
    change L.coord (L.coord.symm 1) * e (e.symm 1) = _
    simp
  have hN : N ≤ f.toLinearMap.ker := (T.no_relations.le.trans bot_le)
  let g := N.liftQL f hN
  let j : ℂ →L[ℂ] T.space := (ContinuousLinearMap.id ℂ ℂ).smulRight (N.mkQ w)
  have : T2Space T.space := T.separated
  have hi : (j.comp g).comp N.mkQL = N.mkQL := by
    apply CompletedTensor.ext
    intro a b
    change f (pureTensor a b) • N.mkQ w = N.mkQ (pureTensor a b)
    rw [hf]
    change (L.coord a * e b) • N.mkQ (CompletedTensor.pure u v) =
      N.mkQ (CompletedTensor.pure a b)
    have hu : L.coord a • u = a := by apply L.coord.injective; simp [u]
    have hv : e b • v = b := by apply e.injective; simp [v]
    calc
      _ = N.mkQ (CompletedTensor.pure (L.coord a • u) (e b • v)) := by
        rw [map_smul CompletedTensor.pure,LinearMap.smul_apply,map_smul,map_smul,
          map_smul,mul_smul]
      _ = _ := by rw [hu,hv]
  refine ⟨{ toLinearMap := g.toLinearMap
            invFun := j
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := g.continuous
            continuous_invFun := j.continuous }⟩
  · intro z
    obtain ⟨y,rfl⟩ := N.mkQ_surjective z
    exact DFunLike.congr_fun hi y
  · intro z
    change g (z • N.mkQ w) = z
    rw [map_smul]
    change z * f w = z
    rw [h₀,mul_one]

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
