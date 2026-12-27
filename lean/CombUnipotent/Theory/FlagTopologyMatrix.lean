import CombUnipotent.Theory.PrincipalFlag

/-! # Topology of the native matrix quotient in arbitrary finite coordinates -/

noncomputable section

namespace BMSZ.Theory.FlagTopology
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open Analysis.SectionTen.InductionStep
open FineMatrix.Native (full restricted character)
open Topology
open scoped Classical Matrix

variable {S : ClassicalGroup} {X : Type} [TopologicalSpace X]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (u : W ≃ₗ[ℂ] S.V)

def written (u : W ≃ₗ[ℂ] S.V) (g : S.H) : W ≃ₗ[ℂ] W :=
  u.trans ((S.matrix.rep g).val.trans u.symm)

theorem continuous_of_written (f : X → S.H) (hf : ∀ x, Continuous fun t ↦ written u (f t) x) :
    Continuous f := by
  apply S.native.native.continuous_iff.mpr
  let b := S.space.polarBasis
  refine continuous_matrix fun i j ↦ ?_
  let l : W →ₗ[ℂ] ℂ := (b.coord i).comp u.toLinearMap
  refine (l.continuous_of_finiteDimensional.comp (hf (u.symm (b j)))).congr ?_
  intro t
  change b.repr (u (u.symm ((S.matrix.rep (f t)).val (u (u.symm (b j)))))) i =
    LinearMap.toMatrix b b (S.matrix.rep (f t)).val.toLinearMap i j
  rw [u.apply_symm_apply,u.apply_symm_apply,LinearMap.toMatrix_apply]
  rfl

omit [FiniteDimensional ℂ W] in
theorem continuous_written (x : W) : Continuous fun g : S.H ↦ written u g x := by
  let b := S.space.polarBasis
  have hm : Continuous S.matrix.matrix := S.native.native.continuous
  have hc := hm.matrix_mulVec (continuous_const (y := (b.repr (u x) :
    Fin (Module.finrank ℂ S.V) → ℂ)))
  let l := (b.equivFun.symm.trans u.symm).toLinearMap
  refine (l.continuous_of_finiteDimensional.comp hc).congr ?_
  intro g
  change u.symm (b.equivFun.symm (LinearMap.toMatrix b b (S.matrix.rep g).val.toLinearMap *ᵥ
    (b.repr (u x) : Fin (Module.finrank ℂ S.V) → ℂ))) = _
  rw [LinearMap.toMatrix_mulVec_repr,← b.equivFun_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem matrix_criterion (f : X → S.H) :
    Continuous f ↔ ∀ x, Continuous fun t ↦ written u (f t) x :=
  ⟨fun h x ↦ (continuous_written u x).comp h,continuous_of_written u f⟩

theorem faithful_cover (d : S.CoverData) (hl : S.sig.kind ≠ .M) :
    IsClosedEmbedding S.native.cover.proj :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap S.native.cover.cont
    (d.linear hl) S.native.cover.proper.isClosedMap

end BMSZ.Theory.FlagTopology
