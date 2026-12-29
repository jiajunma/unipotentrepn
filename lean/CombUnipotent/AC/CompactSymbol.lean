import CombUnipotent.AC.WeightedCompact

/-! # The two compact factors on pure symbols -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

open MvPolynomial BMSZ.AC.Affine ClassicalSpace.MomentTangent
variable {δ : Type} [Fintype δ] (d : Affine.Frame Q δ)

open Filtered Filtered.Natural
variable {M : HC s X} (F : HC.Filtration M)
  (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
  (hs : ClassicalCover s)

namespace Model

theorem gradedCompact_pair (g : G) :
    ∀ p z, Z.gradedCompact F hv hs g (p ⊗ₜ[ℂ] z) =
      a g p ⊗ₜ[ℂ] F.good.graded g z := by
  have h0 : a g 0 = 0 := map_zero (Z.actions.linearAction g)
  apply Fock.by_terms
  · simp [h0]
  · intro p r x hp hr
    rw [TensorProduct.add_tmul,map_add,hp,hr,Z.actions.add,TensorProduct.add_tmul]
  · simp
  · intro p x y hx hy
    rw [TensorProduct.tmul_add,map_add,hx,hy,map_add,TensorProduct.tmul_add]
  intro j p m x
  apply (TensorSymbol.equiv F.levels (Z.tensorRaising F.levels)).injective
  rw [Z.gradedCompact_read,TensorSymbol.equiv_pure,linearMove_apply,move_term,Good.graded,
    move_term]
  let p' := adapted (a g) (Z.source_degree g) p
  let x' : F.levels.space m := ⟨_,F.good.stable g m _ x.prop⟩
  exact (TensorSymbol.equiv_pure _ (Z.tensorRaising F.levels) p' x').symm

theorem weighted_strict :
    (Compact.Strict fun g ↦ (Z.weightedCompact F hv hs g).op) ∧
    (Compact.Strict (k := ℂ) (U := ↥(Z.weighted F).rees) fun g ↦ (Z.weightedCompact F hv hs g).lift) ∧
      Compact.Strict (Z.gradedCompact F hv hs) := by
  apply Compact.strict_rees (Z.weightedCompact F hv hs) hs _ _ (Z.weighted_onto F) (Z.weighted_compact F hv hs)
  · exact Relative.pair_coefficients (Z.sourceHC hs hv) M
  intro g h x
  exact DFunLike.congr_fun ((Z.relative M hv hs).coeff.map_mul g h).symm x

end Model

end BMSZ.AC
