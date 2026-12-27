import CombUnipotent.Theory.InducedUnitaryTensorMap

/-! # Invariant pullbacks and irreducible smooth tensor products -/

noncomputable section

namespace BMSZ.Theory.InducedUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open Analysis
open scoped InnerProductSpace

variable {G H : Type} [Group G] [Group H] {X : Action G} {Y : Action H}

theorem tensorOperators_pure (g : G × H) (x : X.V) (y : Y.V) :
    tensorOperators X Y g (pureTensor x y) = pureTensor (X.act g.1 x) (Y.act g.2 y) :=
  tensor_pure g x y

namespace HilbertMap

variable (U : HilbertMap X) (V : HilbertMap Y)

/-- Invariance extends separately in the two arguments. A pure-tensor
calculation on the diagonal alone would not justify this extension. -/
theorem project_invariant (g : G × H) (u v : CompletedTensor X.V Y.V) :
    ⟪U.project V (tensorOperators X Y g u),U.project V (tensorOperators X Y g v)⟫_ℂ =
      ⟪U.project V u,U.project V v⟫_ℂ := by
  let A := (U.project V).comp (tensorOperators X Y g)
  let B := U.project V
  change ⟪A u,A v⟫_ℂ = ⟪B u,B v⟫_ℂ
  refine CompletedTensor.induct (P := fun z ↦ ⟪A z,A v⟫_ℂ = ⟪B z,B v⟫_ℂ)
    u (isClosed_eq (A.continuous.inner continuous_const)
      (B.continuous.inner continuous_const)) ?_ ?_
  · intro x y
    refine CompletedTensor.induct
      (P := fun z ↦ ⟪A (pureTensor x y),A z⟫_ℂ = ⟪B (pureTensor x y),B z⟫_ℂ)
      v (isClosed_eq (continuous_const.inner A.continuous)
        (continuous_const.inner B.continuous)) ?_ ?_
    · intro w z
      simp only [A,B,ContinuousLinearMap.comp_apply,tensorOperators_pure,project_inner,
        U.invariant,V.invariant]
    · intro v w hv hw
      rw [map_add,map_add,inner_add_right,inner_add_right,hv,hw]
  · intro v w hv hw
    rw [map_add,map_add,inner_add_left,inner_add_left,hv,hw]

def product : HilbertMap (tensor X Y) where
  E := Analysis.Positive.HilbertTensor.Space U.E V.E
  embed := U.project V
  invariant := U.project_invariant V

theorem product_pure {x : X.V} {y : Y.V} (hx : U.embed x ≠ 0) (hy : V.embed y ≠ 0) :
    (U.product V).embed (pureTensor x y) ≠ 0 := U.project_nonzero V hx hy

end HilbertMap

theorem nonzero_pure (h : Nontrivial (tensor X Y).V) :
    ∃ (x : X.V) (y : Y.V), pureTensor x y ≠ 0 := by
  obtain ⟨v,hv⟩ := exists_ne (0 : (tensor X Y).V)
  by_contra! hz
  apply hv
  exact CompletedTensor.induct (P := fun z : CompletedTensor X.V Y.V ↦ z = 0) v
    (isClosed_eq continuous_id continuous_const) hz fun _ _ ha hb ↦ by rw [ha,hb,zero_add]

theorem tensor_unitarizable (hx : UnitaryLift.Unitarizable X)
    (hy : UnitaryLift.Unitarizable Y) (hs : (tensor X Y).Simple) :
    UnitaryLift.Unitarizable (tensor X Y) := by
  obtain ⟨U,hu⟩ := hilbert_iff.mp hx
  obtain ⟨V,hv⟩ := hilbert_iff.mp hy
  obtain ⟨x,y,hxy⟩ := nonzero_pure hs.1
  apply (U.product V).unitarizable_of_simple hs
    (x := pureTensor x y)
  apply U.product_pure
  · intro he
    have hz := hu (he.trans (map_zero U.embed).symm)
    apply hxy
    change CompletedTensor.pure x y = 0
    rw [hz,map_zero,LinearMap.zero_apply]
  · intro he
    have hz := hv (he.trans (map_zero V.embed).symm)
    apply hxy
    change CompletedTensor.pure x y = 0
    rw [hz,map_zero]

end BMSZ.Theory.InducedUnitary
