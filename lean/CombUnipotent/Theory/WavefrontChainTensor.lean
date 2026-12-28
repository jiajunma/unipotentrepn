import CombUnipotent.Theory.WavefrontChainOperators

/-! # The two actions on the tensor with simultaneous changes of source and oscillator -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen Analysis.StarExact
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X Y : Smooth A} {x : ℕ} {xs : DualPart}
open Analysis (CompletedTensor Model pureTensor)
open Analysis.Heisenberg Analysis.RootDensity Analysis.SectionTen.Moment
open GoodTower

variable {t : Theta S X x} {v : Theta S Y x} {p : Paint (x :: xs)}
  {f : X.E ≃L[ℂ] Y.E} {i : Model t.l ≃L[ℂ] Model v.l}

theorem source_tensor (hi : SameOscillator t v i) (hf : ∀ g x, f (X.π g x) = Y.π g (f x))
    (hc : t.before.val = v.before.val)
    (g : A.G) (z : CompletedTensor X.E (Model t.l)) :
    CompletedTensor.congr f i (CompletedTensor.map (t.input g) (Analysis.Symplectic.source t.Ω g) z) =
      CompletedTensor.map (v.input g) (Analysis.Symplectic.source v.Ω g) (CompletedTensor.congr f i z) := by
  let j := (CompletedTensor.congr f i).toContinuousLinearMap
  apply DFunLike.congr_fun (CompletedTensor.ext
    (j.comp (CompletedTensor.map (t.input g) (Analysis.Symplectic.source t.Ω g)))
    ((CompletedTensor.map (v.input g) (Analysis.Symplectic.source v.Ω g)).comp j) ?_) z
  intro x y
  simp only [j,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    CompletedTensor.map_pure,CompletedTensor.congr_pure]
  have he : f (t.input g x) = v.input g (f x) := by
    change f (t.before.val g • X.π g x) = v.before.val g • Y.π g (f x)
    rw [hc,map_smul,hf]
  exact congrArg₂ pureTensor he (hi 1 g y)

theorem target_tensor (hi : SameOscillator t v i)
    (g : S.G) (z : CompletedTensor X.E (Model t.l)) :
    CompletedTensor.congr f i ((Analysis.Symplectic.target t.Ω).onTensor X.E g z) =
      (Analysis.Symplectic.target v.Ω).onTensor Y.E g (CompletedTensor.congr f i z) := by
  let j := (CompletedTensor.congr f i).toContinuousLinearMap
  apply DFunLike.congr_fun (CompletedTensor.ext
    (j.comp ((Analysis.Symplectic.target t.Ω).onTensor X.E g))
    (((Analysis.Symplectic.target v.Ω).onTensor Y.E g).comp j) ?_) z
  intro x y
  change CompletedTensor.congr f i (CompletedTensor.map (ContinuousLinearMap.id ℂ X.E)
      ((Analysis.Symplectic.target t.Ω).act g) (pureTensor x y)) =
    CompletedTensor.map (ContinuousLinearMap.id ℂ Y.E)
      ((Analysis.Symplectic.target v.Ω).act g) (CompletedTensor.congr f i (pureTensor x y))
  simp only [CompletedTensor.map_pure,CompletedTensor.congr_pure,
    ContinuousLinearMap.id_apply]
  exact congrArg (pureTensor (f x)) (hi g 1 y)

end BMSZ.Theory.WavefrontRow
