import CombUnipotent.Howe.FullProjection

/-!
# The dual of the full lift as a space of source maps

The dual here consists of continuous functionals. The comparison is
linear and needs no choice of topology on either space of operators.
It follows from the scalar coefficient construction and the universal
property of the completed coinvariants, without simplicity hypotheses.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual BMSZ.Howe

attribute [local instance] Two.model_poly CompletedTensor.polynormable
  StarExact.full_smul StarExact.full_t2

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {J : Pairing X.V U.V} [PolynormableSpace ℂ U.V]
  (a : Contragredient P.source (operators X) (operators U) J)

include a in
theorem source_coefficient (M : LiftSpace P.ω (operators U) →L[ℂ] ℂ) :
    ∃ T : P.sourceMaps X, ∀ w u,
      J (T.val w) u = M ((differences P.ω (operators U)).mkQ (pureTensor u w)) := by
  let b := (P.fullProjection U).restrict
  let T := scalarMap a b (P.fullProjection_cw U a.right) M
  have h (w u) : J (T w) u = M (b.B u w) := scalar_apply a b (P.fullProjection_cw U a.right) M w u
  refine ⟨⟨T,?_⟩,h⟩
  intro g w
  apply (OpenCell.Compact.flip_paired a.pairing).ext
  intro u
  change J (T (P.howePair.W.act (1,g) w)) u = J (operators X g (T w)) u
  refine (h _ _).trans ((congrArg M (b.source_act g u w)).trans ((h w (operators U g⁻¹ u)).symm.trans ?_))
  change J (T w) (operators U g⁻¹ u) = _
  rw [a.pairing.adjoint,inv_inv]

include a in
theorem source_descent (T : P.sourceMaps X) :
    ∃ M : LiftSpace P.ω (operators U) →L[ℂ] ℂ, ∀ w u,
      J (T.val w) u = M ((differences P.ω (operators U)).mkQ (pureTensor u w)) := by
  let B : U.V →ₗ[ℂ] Model P.dim →ₗ[ℂ] ℂ := (J.comp T.val.toLinearMap).flip
  have hc : Continuous fun z : U.V × Model P.dim ↦ B z.1 z.2 :=
    a.pairing.continuous.comp ((T.val.continuous.comp continuous_snd).prodMk continuous_fst)
  obtain ⟨L,hL⟩ := OpenCell.Induction.extend B hc
  have ht : ∀ g w, T.val (P.sourceOperators g w) = operators X g (T.val w) := T.prop
  have hi (g : A.G) : L.comp (P.diagonalSource (operators U) g) = L := by
    apply CompletedTensor.ext
    intro u w
    rw [ContinuousLinearMap.comp_apply,diagonal_pure,hL,hL]
    change J (T.val (P.sourceOperators g w)) (operators U g u) = J (T.val w) u
    rw [ht,a.pairing.adjoint]
    change J ((operators X g⁻¹ * operators X g) (T.val w)) u = _
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  let N := differences P.ω (operators U)
  have hn : N ≤ L.toLinearMap.ker := StarExact.relations_le_ker
    (P.diagonalSource (operators U)) _ L.isClosed_ker (fun g z ↦ DFunLike.congr_fun (hi g) z)
  exact ⟨N.liftQL L hn,fun w u ↦ (hL u w).symm⟩

def sourceCoefficient : (LiftSpace P.ω (operators U) →L[ℂ] ℂ) →ₗ[ℂ] P.sourceMaps X where
  toFun M := (source_coefficient a M).choose
  map_add' M N := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro w
    apply (OpenCell.Compact.flip_paired a.pairing).ext
    intro u
    change J ((source_coefficient a (M + N)).choose.val w) u =
      J ((source_coefficient a M).choose.val w + (source_coefficient a N).choose.val w) u
    rw [map_add,LinearMap.add_apply,(source_coefficient a (M + N)).choose_spec,
      (source_coefficient a M).choose_spec,(source_coefficient a N).choose_spec]
    rfl
  map_smul' c M := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro w
    apply (OpenCell.Compact.flip_paired a.pairing).ext
    intro u
    change J ((source_coefficient a (c • M)).choose.val w) u =
      J (c • (source_coefficient a M).choose.val w) u
    rw [map_smul,LinearMap.smul_apply,(source_coefficient a (c • M)).choose_spec,
      (source_coefficient a M).choose_spec]
    rfl

theorem sourceCoefficient_value (M : LiftSpace P.ω (operators U) →L[ℂ] ℂ) (w) (u) :
    J ((sourceCoefficient (P := P) a M).val w) u =
      M ((differences P.ω (operators U)).mkQ (pureTensor u w)) :=
  (source_coefficient a M).choose_spec w u

theorem sourceCoefficient_bijective : Function.Bijective (sourceCoefficient (P := P) a) := by
  constructor
  · intro M N h
    let D := differences P.ω (operators U)
    have he : M.comp D.mkQL = N.comp D.mkQL := by
      apply CompletedTensor.ext
      intro u w
      exact (sourceCoefficient_value a M w u).symm.trans (by
        rw [h]
        exact sourceCoefficient_value a N w u)
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨w,rfl⟩ := D.mkQ_surjective z
    exact DFunLike.congr_fun he w
  intro T
  obtain ⟨M,hm⟩ := source_descent a T
  refine ⟨M,Subtype.ext (ContinuousLinearMap.ext fun w ↦ ?_)⟩
  apply (OpenCell.Compact.flip_paired a.pairing).ext
  exact fun u ↦ (sourceCoefficient_value a M w u).trans (hm w u).symm

def sourceHomEquiv : (LiftSpace P.ω (operators U) →L[ℂ] ℂ) ≃ₗ[ℂ] P.sourceMaps X :=
  LinearEquiv.ofBijective (sourceCoefficient (P := P) a) (sourceCoefficient_bijective (P := P) a)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
