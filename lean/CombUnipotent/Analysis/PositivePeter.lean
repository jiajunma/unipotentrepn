import CombUnipotent.Analysis.SphericalVectorUnitary
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Compact averaging of a rank-one operator -/

noncomputable section
namespace BMSZ.Analysis.Positive.PeterWeyl
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]

def projector (v : P) : P →L[ℂ] P := (innerSL ℂ v).smulRight v

theorem projector_apply (v w : P) : projector v w = ⟪v,w⟫_ℂ • v := rfl

theorem projector_cont : Continuous (projector (P := P)) :=
  ((ContinuousLinearMap.smulRightL ℂ ℂ ℂ P P).continuous.comp
    (innerSL ℂ (E := P)).continuous).clm_apply continuous_id

theorem projector_compact (v : P) : IsCompactOperator (projector v) := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  exact (isCompactOperator_of_locallyCompactSpace_rng L).comp_clm (innerSL ℂ v)

variable [CompleteSpace P] {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] (dk : Measure K) [IsFiniteMeasure dk]
  (π : Action K P) (v : P) (hv : Continuous fun k ↦ π k v)

def average := ∫ k, projector (π k v) ∂dk

include hv

theorem compact : IsCompactOperator (average dk π v) := by
  let S := (compactOperator (RingHom.id ℂ) P P).restrictScalars ℝ
  have : IsClosed (S : Set (P →L[ℂ] P)) := isClosed_setOfPred_isCompactOperator
  have : CompleteSpace S := IsClosed.completeSpace_coe
  let f : K → S := fun k ↦ ⟨projector (π k v),projector_compact _⟩
  have hc : Continuous f := (projector_cont.comp hv).subtype_mk _
  have hi := hc.integrable_of_hasCompactSupport (μ := dk) (HasCompactSupport.of_compactSpace _)
  have he := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (E := S) (Fₗ := P →L[ℂ] P) S.subtypeL hi
  change average dk π v = S.subtypeL (∫ k, f k ∂dk) at he
  rw [he]
  exact (∫ k, f k ∂dk).property

omit [CompleteSpace P] in
theorem value (w : P) :
    average dk π v w = ∫ k, ⟪π k v,w⟫_ℂ • π k v ∂dk :=
  ContinuousLinearMap.integral_apply
    ((projector_cont.comp hv).integrable_of_hasCompactSupport
      (μ := dk) (HasCompactSupport.of_compactSpace _)) w

theorem entry (u w : P) :
    ⟪u,average dk π v w⟫_ℂ = ∫ k, ⟪π k v,w⟫_ℂ * ⟪u,π k v⟫_ℂ ∂dk := by
  have h : Continuous fun k ↦ ⟪π k v,w⟫_ℂ • π k v := (hv.inner continuous_const).smul hv
  rw [value dk π v hv,← integral_inner (h.integrable_of_hasCompactSupport
    (μ := dk) (HasCompactSupport.of_compactSpace _))]
  simp only [inner_smul_right]

theorem symmetric : (average dk π v).IsSymmetric := by
  intro x y
  change ⟪average dk π v x,y⟫_ℂ = ⟪x,average dk π v y⟫_ℂ
  rw [← inner_conj_symm,entry dk π v hv,entry dk π v hv,← integral_conj]
  simp only [map_mul,inner_conj_symm,mul_comm]

theorem nonzero [dk.IsOpenPosMeasure] (hn : v ≠ 0) : average dk π v ≠ 0 := by
  have h : Continuous fun k ↦ ‖⟪π k v,v⟫_ℂ‖ ^ 2 := (hv.inner continuous_const).norm.pow _
  have hp := integral_pos_of_integrable_nonneg_ne_zero (μ := dk) (x := 1) h
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ ↦ sq_nonneg _) (by simp [hn])
  have he := entry dk π v hv v v
  have ha (k : K) : ⟪π k v,v⟫_ℂ * ⟪v,π k v⟫_ℂ = (↑(‖⟪π k v,v⟫_ℂ‖ ^ 2) : ℂ) := by
    rw [← inner_conj_symm (𝕜 := ℂ) v (π k v),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [ha] at he
  rw [integral_complex_ofReal] at he
  intro h0
  rw [h0] at he
  change ⟪v,(0:P)⟫_ℂ = _ at he
  rw [inner_zero_right,eq_comm,Complex.ofReal_eq_zero] at he
  exact hp.ne' he

theorem commute [MeasurableMul K] [dk.IsMulLeftInvariant] (g : K) (w : P) :
    average dk π v (π g w) = π g (average dk π v w) := by
  have h : Continuous fun k ↦ ⟪π k v,w⟫_ℂ • π k v := (hv.inner continuous_const).smul hv
  rw [value dk π v hv,value dk π v hv,← integral_mul_left_eq_self _ g]
  change _ = (π g).toContinuousLinearEquiv.toContinuousLinearMap _
  rw [← ContinuousLinearMap.integral_comp_comm _
    (h.integrable_of_hasCompactSupport (μ := dk) (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  change _ = π g (⟪π k v,w⟫_ℂ • π k v)
  dsimp only
  rw [map_smul,map_mul]
  change ⟪π g (π k v),π g w⟫_ℂ • π g (π k v) = _
  rw [(π g).inner_map_map]

end BMSZ.Analysis.Positive.PeterWeyl
