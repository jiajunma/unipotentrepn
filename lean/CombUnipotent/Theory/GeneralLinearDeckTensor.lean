import CombUnipotent.Theory.GeneralLinearDeckProjection

/-! # The genuine smooth projective tensor on the metaplectic Levi -/

noncomputable section

namespace BMSZ.Theory.MetaplecticLevi
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate
open Analysis.SectionTen.InductionStep Analysis.Symplectic.Two UnitaryLift
open GoodUnitary (Slots)

open InducedUnitary

variable {T : Tower} {C : Charts T} {S : Stage} {z : Signs}
  (u : Position C S .M z) (d : S.toClassicalGroup.CoverData)
  {L : A.Linear} (F : GLUnitary.Family L) (hr : L.quaternionic = false)
  (x : L.model.U) (y : C.Unip S.rows .M z)

theorem simultaneous_trivial :
    (tensor (GLUnitary.covered hr (F.rep x)) (T.rep .M z y.val)).act
      (simultaneous u d L.rows) = 1 :=
  tensor_sign _ (GLUnitary.covered_deck hr _) (residual_genuine u d y.property)

theorem diagonal_trivial : diagonal u d L.rows ≤
    (tensor (GLUnitary.covered hr (F.rep x)) (T.rep .M z y.val)).act.ker :=
  tensor_sign_kernel (simultaneous u d L.rows) (fun _ hx ↦ hx)
    (GLUnitary.covered_deck hr _) (residual_genuine u d y.property)

/-- The actual action of the quotient on the completed projective tensor product. -/
def action : Action (Levi u d L.rows) :=
  InducedUnitary.descend (tensor (GLUnitary.covered hr (F.rep x)) (T.rep .M z y.val))
    (diagonal u d L.rows) (diagonal_trivial u d F hr x y)

theorem action_apply (g : Product T z L.rows) :
    (action u d F hr x y).act (quotient u d L.rows g) =
      (tensor (GLUnitary.covered hr (F.rep x)) (T.rep .M z y.val)).act g := rfl

theorem lift_independent (g h : Product T z L.rows)
    (he : quotient u d L.rows g = quotient u d L.rows h) :
    (tensor (GLUnitary.covered hr (F.rep x)) (T.rep .M z y.val)).act g =
      (tensor (GLUnitary.covered hr (F.rep x)) (T.rep .M z y.val)).act h :=
  congrArg (action u d F hr x y).act he

theorem action_pure (g : Product T z L.rows)
    (v : (GLUnitary.covered hr (F.rep x)).V) (w : (T.rep .M z y.val).V) :
    (action u d F hr x y).act (quotient u d L.rows g) (Analysis.pureTensor v w) =
      Analysis.pureTensor ((GLUnitary.covered hr (F.rep x)).act g.1 v)
        ((T.rep .M z y.val).act g.2 w) :=
  tensor_pure _ _ _

theorem action_genuine (v : (action u d F hr x y).V) :
    (action u d F hr x y).act (epsilon u d L.rows) v = -v := by
  let X := GLUnitary.covered hr (F.rep x)
  let Y := T.rep .M z y.val
  let g : Product T z L.rows := (GLUnitary.deck _,1)
  have hX : ∀ x, X.act g.1 x = (-1 : ℂ) • x := by
    intro v
    rw [neg_one_smul]
    exact GLUnitary.covered_deck hr _ v
  have hY : ∀ y, Y.act g.2 y = (1 : ℂ) • y := by
    intro w
    change Y.act 1 w = _
    rw [map_one,one_smul]
    rfl
  have h := tensor_scalar g (-1) 1 (X := X) (Y := Y) hX hY v
  rw [mul_one] at h
  exact h.trans (neg_one_smul ℂ _)

theorem action_simple :
    (action u d F hr x y).Simple ↔
      (tensor (GLUnitary.covered hr (F.rep x)) (T.rep .M z y.val)).Simple :=
  descend_simple _

theorem action_unitary :
    Unitarizable (action u d F hr x y) ↔
      Unitarizable (tensor (GLUnitary.covered hr (F.rep x)) (T.rep .M z y.val)) :=
  descend_unitarizable _

variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] (hL : A.Problem.linear L ∈ D.typeA)
  (hF : F ∈ D.linearFamilies L)

include hL hF in
theorem action_unitary_of_simple (hy : Unitarizable (T.rep .M z y.val))
    (hs : (action u d F hr x y).Simple) : Unitarizable (action u d F hr x y) :=
  (action_unitary u d F hr x y).mpr (tensor_unitarizable (F.covered_unitary hL hF hr x).1
    hy ((action_simple u d F hr x y).mp hs))

end BMSZ.Theory.MetaplecticLevi
