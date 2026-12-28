import CombUnipotent.Theory.ActualIntegralPlan

/-! # Changing the oscillator realization in a registered row -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen Analysis.StarExact
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X : Smooth A} {x : ℕ} {xs : DualPart}
open Analysis (CompletedTensor Model pureTensor)
open Analysis.Heisenberg Analysis.RootDensity Analysis.SectionTen.Moment
open GoodTower

namespace IntegralChange
variable {t t' : Theta S X x} {p : Paint (x :: xs)}

theorem same_characters (h : t.Characters p) (h' : t'.Characters p) :
    t.before.val = t'.before.val ∧ t.after.val = t'.after.val := by
  constructor
  · cases e : p.before
    · rw [h.before_one e,h'.before_one e]
    exact MonoidHom.ext fun g ↦ (h.before_det e g).trans (h'.before_det e g).symm
  cases e : p.after
  · rw [h.after_one e,h'.after_one e]
  have hc (g : S.G) : (t.after.val * t'.after.val) g = 1 := by
    apply Kernel.determines_of_surjective _ S.onto
    intro k hk
    rw [MonoidHom.mul_apply]
    rw [show t.after.val k = t'.after.val k from (h.after_det e ⟨k,hk⟩).trans
      (h'.after_det e ⟨k,hk⟩).symm,t'.after_sq]
  apply MonoidHom.ext
  intro g
  have hn : t'.after.val g ≠ 0 := isUnit_iff_ne_zero.mp ((Group.isUnit g).map t'.after.val)
  exact mul_right_cancel₀ hn ((hc g).trans (t'.after_sq g).symm)

/-- The two models realize the same action of the product groups. -/
def Intertwines (t t' : Theta S X x) (i : Model t.l ≃L[ℂ] Model t'.l) :=
  ∀ g h y, i ((t.Ω.atPoint (g,h)).op y) = (t'.Ω.atPoint (g,h)).op (i y)

theorem common {T : Tower} {C : Charts T} {W : Tensors T}
    {s z w} {u : Position C S s z} {v : Position C A s.dual w}
    (q : W.Realization u v t.Ω) (q' : W.Realization u v t'.Ω) :
    ∃ i, Intertwines t t' i := by
  obtain ⟨i,hi⟩ := q
  obtain ⟨j,hj⟩ := q'
  refine ⟨i.trans j.symm,fun g h y ↦ ?_⟩
  apply j.injective
  rw [ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.trans_apply,j.apply_symm_apply,
    hj,j.apply_symm_apply,hi]

abbrev onTensor (t t' : Theta S X x) (i : Model t.l ≃L[ℂ] Model t'.l) :=
  CompletedTensor.congr (ContinuousLinearEquiv.refl ℂ X.E) i

variable {i : Model t.l ≃L[ℂ] Model t'.l}

theorem source_tensor (hi : Intertwines t t' i) (hc : t.before.val = t'.before.val)
    (g : A.G) (z : CompletedTensor X.E (Model t.l)) :
    onTensor t t' i (CompletedTensor.map (t.input g) (Analysis.Symplectic.source t.Ω g) z) =
      CompletedTensor.map (t'.input g) (Analysis.Symplectic.source t'.Ω g) (onTensor t t' i z) := by
  let j := (onTensor t t' i).toContinuousLinearMap
  apply DFunLike.congr_fun (CompletedTensor.ext
    (j.comp (CompletedTensor.map (t.input g) (Analysis.Symplectic.source t.Ω g)))
    ((CompletedTensor.map (t'.input g) (Analysis.Symplectic.source t'.Ω g)).comp j) ?_) z
  intro x y
  simp only [j,onTensor,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    CompletedTensor.map_pure,CompletedTensor.congr_pure,ContinuousLinearEquiv.refl_apply]
  have he : t.input g x = t'.input g x := by
    change t.before.val g • X.π g x = t'.before.val g • X.π g x
    rw [hc]
  exact congrArg₂ pureTensor he (hi 1 g y)

theorem target_tensor (hi : Intertwines t t' i)
    (g : S.G) (z : CompletedTensor X.E (Model t.l)) :
    onTensor t t' i ((Analysis.Symplectic.target t.Ω).onTensor X.E g z) =
      (Analysis.Symplectic.target t'.Ω).onTensor X.E g (onTensor t t' i z) := by
  let j := (onTensor t t' i).toContinuousLinearMap
  apply DFunLike.congr_fun (CompletedTensor.ext
    (j.comp ((Analysis.Symplectic.target t.Ω).onTensor X.E g))
    (((Analysis.Symplectic.target t'.Ω).onTensor X.E g).comp j) ?_) z
  intro x y
  change onTensor t t' i (CompletedTensor.map (ContinuousLinearMap.id ℂ X.E)
      ((Analysis.Symplectic.target t.Ω).act g) (pureTensor x y)) =
    CompletedTensor.map (ContinuousLinearMap.id ℂ X.E)
      ((Analysis.Symplectic.target t'.Ω).act g) (onTensor t t' i (pureTensor x y))
  simp only [onTensor,CompletedTensor.map_pure,CompletedTensor.congr_pure,
    ContinuousLinearEquiv.refl_apply,ContinuousLinearMap.id_apply]
  exact congrArg (pureTensor x) (hi g 1 y)

end IntegralChange

end BMSZ.Theory
