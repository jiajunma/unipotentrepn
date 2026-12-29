import CombUnipotent.Analysis.NativeClosure
import CombUnipotent.Analysis.NativeAdmissible
import CombUnipotent.Howe.Zero

/-!
# Compact finite columns of the full theta lift

In the Hausdorff lift, fixing any source-compact finite oscillator vector
gives a finite-dimensional image of the entire source representation.
If the oscillator is a line this proves finite length of the whole lift,
including for reducible inputs and for a zero output.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open QuotientDual Symplectic MeasureTheory BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.Moment.Fock.Analytic
open Theory.InducedUnitary
attribute [local instance] dk_compact dk_count dk_open dk_finite dk_right dk_inv
  Two.model_poly CompletedTensor.polynormable polynormable_quotient

variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}

namespace SchrödingerPair

variable (P : SchrödingerPair S A)

set_option maxHeartbeats 800000 in
/-- This uses just the source compact subgroup. There is no assumption
about any compact multiplicity in the full lift. -/
theorem finite_column (a : CasselmanWallach P.source π) (v : Model P.dim)
    (hv : FiniteOrbit A.native.K.subtype (rightAction P.ω) v) :
    FiniteDimensional ℂ (LinearMap.range (pure P.ω π v)) := by
  have := a.poly
  have := separating_lift P.ω π
  have hc : Continuous fun k : A.native.K ↦ rightAction P.ω k.val v :=
    (P.ω.strong v).comp (continuous_const.prodMk continuous_subtypeVal)
  obtain ⟨κ, hk, hf, h⟩ := finite_reproduced A.dk A.native.K.subtype (rightAction P.ω) v hc hv
  obtain ⟨M, hm, he⟩ := a.admissible κ hk hf
  let q := pure P.ω π
  apply Submodule.finiteDimensional_of_le (S₂ := M.map (q v))
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy, e⟩ := he x
  refine ⟨y, hy, ?_⟩
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  let B : E →L[ℂ] Lift P.ω π :=
    ⟨q v, (continuous_pure P.ω π).comp (continuous_const.prodMk continuous_id)⟩
  let C : Model P.dim →L[ℂ] Lift P.ω π :=
    ⟨q.flip x, (continuous_pure P.ω π).comp (continuous_id.prodMk continuous_const)⟩
  change (L.comp B) y = (L.comp C) v
  rw [e, h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  exact congrArg (fun z ↦ κ k * L z) (source_inv P.ω π k.val v x).symm

/-- The range is closed before we invoke density of pure tensors. -/
theorem finite_full_zero (hz : S.sig.dim = 0 ∨ A.sig.dim = 0)
    (a : CasselmanWallach P.source π) : FiniteDimensional ℂ (Lift P.ω π) := by
  have he : Nonempty (Model P.dim ≃L[ℂ] ℂ) := by
    rw [P.dim_zero_iff.mpr hz]
    exact model_zero
  obtain ⟨e⟩ := he
  let v := e.symm 1
  have h (w : Model P.dim) : w = e w • v := e.injective (by
    rw [map_smul, show e v = 1 from e.apply_symm_apply 1, smul_eq_mul, mul_one])
  have hv : FiniteOrbit A.native.K.subtype (rightAction P.ω) v := by
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {v})
    exact Submodule.span_le.mpr fun w _ ↦ Submodule.mem_span_singleton.mpr ⟨e w, (h w).symm⟩
  have := a.poly
  have := a.count
  have : T2Space (Lift P.ω π) := (P.full_smooth π).separated
  let N := differences P.ω π
  let q := pure P.ω π v
  have : FiniteDimensional ℂ (LinearMap.range q) := P.finite_column a v hv
  apply Module.Finite.of_surjective (LinearMap.range q).subtype
  intro y
  suffices hy : y ∈ LinearMap.range q from ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨z, rfl⟩ := N.mkQ_surjective y
  refine CompletedTensor.induct z ((LinearMap.range q).isClosed_of_finiteDimensional.preimage
    N.continuous_mkQ) ?_ ?_
  · intro x w
    change pure P.ω π w x ∈ LinearMap.range q
    rw [h w, map_smul, LinearMap.smul_apply]
    exact (LinearMap.range q).smul_mem _ (LinearMap.mem_range_self q x)
  intro x y hx hy
  rw [map_add]
  exact (LinearMap.range q).add_mem hx hy

/-- Realize all prescribed derivatives on the actual full lift. -/
theorem full_differential (a : CasselmanWallach P.source π) :
    Nonempty (Differential (S.native.paths P.target.finite) (full P.ω π)) := by
  have := a.poly
  have h : SmoothAlong (S.native.paths P.target.finite) (Symplectic.target P.ω).act := by
    intro i
    let b := (S.native.axes P.target.finite).axis i
    exact P.oscillator_smooth _ ⟨b.cont, b.zero, b.add⟩
  obtain ⟨_, C, _⟩ := full_derivatives P.ω π h
  exact ⟨C⟩

end SchrödingerPair

/-- Every submodule of a finite-dimensional representation consists of
compact finite vectors. Both chain conditions follow in the whole lattice. -/
theorem finite_length_of_finite [FiniteDimensional ℂ E] {d : A.CoverData}
    (D : Differential (A.native.paths d.finite) π) :
    HarishChandra.FiniteLength (π := π) A.native.K.subtype D := by
  have hall (x : E) : FiniteOrbit A.native.K.subtype π x := by
    unfold FiniteOrbit
    infer_instance
  let f := fun M : HarishChandra.Parts (π := π) A.native.K.subtype D ↦ M.val
  exact ⟨⟨le_rfl, fun _ _ _ ↦ hall _, fun _ _ _ ↦ hall _⟩,
    InvImage.wf f (wellFounded_gt (α := Submodule ℂ E)),
    InvImage.wf f (wellFounded_lt (α := Submodule ℂ E))⟩

namespace SchrödingerPair
variable (P : SchrödingerPair S A)

theorem thetaLength_zero (hz : S.sig.dim = 0 ∨ A.sig.dim = 0) : P.ThetaLength := by
  intro X a
  obtain ⟨C⟩ := P.full_differential a
  have := P.finite_full_zero hz a
  exact ⟨C, finite_length_of_finite (d := P.target) C⟩

/-- All presentations in the registered closure assertion are covered. -/
theorem closure_zero (hz : S.sig.dim = 0 ∨ A.sig.dim = 0) : P.HoweClosure :=
  P.closure_iff_length.mpr (P.thetaLength_zero hz)

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
