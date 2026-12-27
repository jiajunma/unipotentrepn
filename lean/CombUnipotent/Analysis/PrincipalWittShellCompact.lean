import CombUnipotent.Analysis.PrincipalWittPaired

/-! # Compactness of the unit shell and stabilizer -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Datum
open Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : Datum X)

def unitShell : Set X := {x | A.dot x x = 1}

theorem dot_smul (t : ℝ) (x y : X) :
    A.dot (t • x) (t • y) = t^2 * A.dot x y := by
  rw [map_smul A.dot,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,pow_two,mul_assoc]

theorem normalize {x : X} (hx : x ≠ 0) :
    (√(A.dot x x))⁻¹ • x ∈ A.unitShell := by
  change A.dot _ _ = 1
  rw [A.dot_smul,inv_pow,sq_sqrt (A.pos _ hx).le,inv_mul_cancel₀ (A.pos _ hx).ne']

theorem norm_scale {x : X} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : X) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

omit [NormedSpace ℝ X] in
theorem norm_unit {x : X} (hx : x ∈ Metric.sphere (0 : X) 1) : x ≠ 0 := by
  intro he
  simp [he] at hx

variable [Nontrivial X]

theorem unit_nonempty : A.unitShell.Nonempty := by
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  exact ⟨_,A.normalize hx⟩

variable [FiniteDimensional ℝ X]

omit [Nontrivial X] in
theorem energy_cont : Continuous (fun x ↦ A.dot x x) := A.dot_cont.comp (continuous_id.prodMk continuous_id)

theorem comparison :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x, m * ‖x‖^2 ≤ A.dot x x ∧ A.dot x x ≤ M * ‖x‖^2 := by
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  have hn : (Metric.sphere (0 : X) 1).Nonempty := ⟨_,norm_scale hx⟩
  obtain ⟨u,hu,hU⟩ := (isCompact_sphere _ _).exists_isMinOn hn A.energy_cont.continuousOn
  obtain ⟨v,hv,hV⟩ := (isCompact_sphere _ _).exists_isMaxOn hn A.energy_cont.continuousOn
  refine ⟨A.dot u u,A.dot v v,A.pos _ (norm_unit hu),A.pos _ (norm_unit hv),fun y ↦ ?_⟩
  by_cases hy : y = 0
  · simp [hy]
  have hm : A.dot u u ≤ A.dot (‖y‖⁻¹ • y) (‖y‖⁻¹ • y) := hU (norm_scale hy)
  have hM : A.dot (‖y‖⁻¹ • y) (‖y‖⁻¹ • y) ≤ A.dot v v := hV (norm_scale hy)
  have hpos : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy) _
  rw [A.dot_smul,inv_pow,← div_eq_inv_mul,le_div_iff₀ hpos] at hm
  rw [A.dot_smul,inv_pow,← div_eq_inv_mul,div_le_iff₀ hpos] at hM
  exact ⟨hm,hM⟩

theorem unit_compact : IsCompact A.unitShell := by
  obtain ⟨m,M,hm,_,h⟩ := A.comparison
  refine (isCompact_closedBall (0 : X) (√(1/m))).of_isClosed_subset
    (isClosed_eq A.energy_cont continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _),
    sq_sqrt (by positivity),le_div_iff₀ hm,mul_comm]
  exact (h x).1.trans_eq hx

theorem compact_bound : ∃ R : ℝ, ∀ k : A.K, ‖k.val.val.1‖ ≤ R := by
  obtain ⟨m,M,hm,hM,h⟩ := A.comparison
  refine ⟨√(M/m),fun k ↦ ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
  intro y
  have he := (h (k.val y)).1.trans (((A.mem_K k.val).mp k.property y y).le.trans (h y).2)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,sq_sqrt (by positivity),
    div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm _ m]
  exact he

instance : CompactSpace A.K := by
  change CompactSpace ↥(A.K : Set A.G)
  rw [← isCompact_iff_compactSpace]
  have he := A.closed_G.isClosedEmbedding_subtypeVal
  apply he.isInducing.isCompact_iff.mpr
  obtain ⟨R,hR⟩ := A.compact_bound
  apply (isCompact_closedBall (0 : End X × End X) R).of_isClosed_subset
    (he.isClosedMap _ A.closed_K)
  rintro _ ⟨g,hg,rfl⟩
  let k : A.K := ⟨g,hg⟩
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  exact ⟨hR k,hR k⁻¹⟩

end BMSZ.Analysis.Principal.Model.Witt.Datum
