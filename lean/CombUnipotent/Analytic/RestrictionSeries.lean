import CombUnipotent.Analytic.LieImages
import CombUnipotent.Analytic.UnitModel
import Mathlib.Analysis.Matrix.Normed

/-! # Intertwining the adjoint operator series under a Lie map -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem lie_map_adjoint_power {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (A : L →ₗ⁅ℂ⁆ M) (x v : L) (n : ℕ) :
    A (((LinearMap.toContinuousLinearMap (toEnd ℂ L L x)) ^ n) v) =
      ((LinearMap.toContinuousLinearMap (toEnd ℂ M M (A x))) ^ n) (A v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change A (⁅x, ((LinearMap.toContinuousLinearMap (toEnd ℂ L L x)) ^ n) v⁆) =
      ⁅A x, ((LinearMap.toContinuousLinearMap (toEnd ℂ M M (A x))) ^ n) (A v)⁆
    rw [LieHom.map_lie A, ih]

theorem adjoint_series_apply {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L] (x v : L) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (((LinearMap.toContinuousLinearMap (toEnd ℂ L L
      x)) ^ n) v)) (NormedSpace.exp (LinearMap.toContinuousLinearMap (toEnd ℂ L L x)) v) := by
  letI : CompleteSpace L := FiniteDimensional.complete ℂ L
  exact hasSum_apply (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (LinearMap.toContinuousLinearMap (toEnd ℂ L L x))) v

theorem lie_map_adjoint_eigen {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (A : L →ₗ⁅ℂ⁆ M) {x v : L} {a : ℂ} (h : ⁅x, v⁆ = a • v) :
    NormedSpace.exp (LinearMap.toContinuousLinearMap (toEnd ℂ M M (A x))) (A v) = Complex.exp a
      • A v := by
  letI : CompleteSpace M := FiniteDimensional.complete ℂ M
  apply exp_on_weight
  change ⁅A x, A v⁆ = a • A v
  rw [← LieHom.map_lie, h, map_smul]

theorem lie_map_reflect_weight {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (A : L →ₗ⁅ℂ⁆ M) (hi : Function.Injective A) (x v : L) (a
    : ℂ) :
    ⁅A x, A v⁆ = a • A v ↔ ⁅x, v⁆ = a • v := by
  rw [← LieHom.map_lie, ← map_smul, hi.eq_iff]

theorem lie_map_reflect_triple {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (A : L →ₗ⁅ℂ⁆ M) (hi : Function.Injective A) (h e f : L)
    :
    Triple (A h) (A e) (A f) ↔ Triple h e f := by
  constructor
  · rintro (t | ⟨hh, he, hf⟩)
    · left
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hh
        exact t.h_ne_zero (by rw [hh, map_zero])
      · apply hi
        rw [LieHom.map_lie]
        exact t.lie_e_f
      · apply hi
        rw [LieHom.map_lie, map_nsmul]
        exact t.lie_h_e_nsmul
      · apply hi
        rw [LieHom.map_lie, map_neg, map_nsmul]
        exact t.lie_h_f_nsmul
    · right
      refine ⟨?_, ?_, ?_⟩
      · apply hi
        rw [hh, map_zero]
      · apply hi
        rw [he, map_zero]
      · apply hi
        rw [hf, map_zero]
  · exact map_triple A

theorem lie_map_semisimple_surj {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (A : L →ₗ⁅ℂ⁆ M) (hs : Function.Surjective A) {x : L} (hx
    : SemisimpleElement x) :
    SemisimpleElement (A x) := by
  apply eq_top_iff.mpr
  have hle : Submodule.map A.toLinearMap (Submodule.span ℂ (weights x)) ≤
      Submodule.span ℂ (weights (A x)) := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨v, hv, rfl⟩
    change ∃ a : ℂ, ⁅A x, A v⁆ = a • A v
    change ∃ a : ℂ, ⁅x, v⁆ = a • v at hv
    rcases hv with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [← LieHom.map_lie A, ha, map_smul]
  rwa [hx, Submodule.map_top, LinearMap.range_eq_top.mpr hs] at hle

theorem lie_map_principal_surj {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (A : L →ₗ⁅ℂ⁆ M) (hs : Function.Surjective A) {p : L} (hp
    : PrincipalGenerators p) :
    PrincipalGenerators (A p) := by
  unfold PrincipalGenerators at hp ⊢
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨x, rfl⟩ := hs y
  have hle :
      LieSubalgebra.lieSpan ℂ L {v : L | ⁅p, v⁆ = 0 ∨ ⁅p, v⁆ = (2 : ℂ) • v ∨ ⁅p, v⁆ = (-2 : ℂ) • v} ≤
        (LieSubalgebra.lieSpan ℂ M {w : M | ⁅A p, w⁆ = 0 ∨ ⁅A p, w⁆ = (2 : ℂ) • w ∨ ⁅A p, w⁆ = (-2 : ℂ) • w}).comap A := by
    refine LieSubalgebra.lieSpan_le.mpr ?_
    intro v hv
    change ⁅p, v⁆ = 0 ∨ ⁅p, v⁆ = (2 : ℂ) • v ∨ ⁅p, v⁆ = (-2 : ℂ) • v at hv
    change A v ∈ LieSubalgebra.lieSpan ℂ M {w : M | ⁅A p, w⁆ = 0 ∨ ⁅A p, w⁆ = (2 : ℂ) • w ∨ ⁅A p, w⁆ = (-2 : ℂ) • w}
    apply LieSubalgebra.subset_lieSpan
    rcases hv with h | h | h
    · left
      rw [← A.map_lie, h, map_zero]
    · right
      left
      rw [← A.map_lie, h, map_smul]
    · right
      right
      rw [← A.map_lie, h, map_smul]
  have hx : x ∈ LieSubalgebra.lieSpan ℂ L {v : L | ⁅p, v⁆ = 0 ∨ ⁅p, v⁆ = (2 : ℂ) • v ∨ ⁅p, v⁆ = (-2 : ℂ) • v} := by
    rw [hp]
    simp
  simpa using hle hx

theorem adjoint_series_map {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (A : L →ₗ⁅ℂ⁆ M) (x v : L) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • A (((LinearMap.toContinuousLinearMap (toEnd ℂ L L
      x)) ^ n) v)) (A (NormedSpace.exp (LinearMap.toContinuousLinearMap (toEnd ℂ L L x)) v)) := by
  let T := LinearMap.toContinuousLinearMap (toEnd ℂ L L x)
  let B := A.toLinearMap.toContinuousLinearMap
  have hm : HasSum (fun n : ℕ ↦ B ((n.factorial : ℂ)⁻¹ • ((T ^ n) v)))
      (B (NormedSpace.exp T v)) :=
    (adjoint_series_apply x v).map B.toLinearMap.toAddMonoidHom B.continuous
  simp only [map_smul] at hm
  exact hm

end BMSZ.Counting.Analytic
