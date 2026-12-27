import CombUnipotent.Analysis.PrincipalModelAction

/-!
# Compact pairing and Cartan reduction

The formula applies on the space of continuous sections and after
restriction along any continuous linear maps into this space.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Frame
open MeasureTheory Real

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} (D : Frame B K) [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] (dk : Measure K) [IsProbabilityMeasure dk]

omit [IsTopologicalGroup G] in
theorem integrable_prod (f h : C(K,ℂ)) : Integrable (fun k ↦ f k * h k) dk :=
  (f.continuous.mul h.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def pair : Pairing C(K,ℂ) C(K,ℂ) :=
  LinearMap.mk₂ ℂ (fun f h : C(K,ℂ) ↦ ∫ k, f k * h k ∂dk)
    (by
      intro f g h
      simp only [add_apply,add_mul]
      exact integral_add (integrable_prod dk f h) (integrable_prod dk g h))
    (by
      intro c f h
      simp only [smul_apply,smul_eq_mul,mul_assoc,integral_const_mul])
    (by
      intro f g h
      simp only [add_apply,mul_add]
      exact integral_add (integrable_prod dk f g) (integrable_prod dk f h))
    (by
      intro c f h
      simp only [smul_apply,smul_eq_mul,mul_left_comm _ c,integral_const_mul])

omit [IsTopologicalGroup G] in
theorem pair_apply (f h : C(K,ℂ)) : pair dk f h = ∫ k, f k * h k ∂dk := rfl

omit [IsTopologicalGroup G] in
theorem pair_continuous : Continuous (fun z : C(K,ℂ) × C(K,ℂ) ↦ pair dk z.1 z.2) := by
  apply pairing_continuous _ (p := normSeminorm ℂ _) (q := normSeminorm ℂ _)
    (C := 1) continuous_norm continuous_norm
  intro f h
  rw [pair_apply,one_mul]
  have hb : ‖∫ k, f k * h k ∂dk‖ ≤ ∫ _ : K, ‖f‖ * ‖h‖ ∂dk := by
    apply norm_integral_le_of_norm_le (integrable_const _)
    filter_upwards with k
    rw [norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm k) (h.norm_coe_le_norm k)
      (norm_nonneg _) (norm_nonneg _)
  simpa using hb

variable {E U : Type*} [AddCommGroup E] [AddCommGroup U] [Module ℂ E] [Module ℂ U]
  [TopologicalSpace E] [TopologicalSpace U] (i : E →L[ℂ] C(K,ℂ)) (j : U →L[ℂ] C(K,ℂ))

def coefficient (g : G) : Pairing E U :=
  (pair dk).compl₁₂ ((D.action 1 g).toLinearMap.comp i.toLinearMap) j.toLinearMap

theorem coefficient_eq (g : G) (x : E) (y : U) :
    D.coefficient dk i j g x y = pair dk (D.translate 1 g (i x)) (j y) := rfl

theorem coefficient_continuous (x : E) (y : U) :
    Continuous (fun g ↦ D.coefficient dk i j g x y) := by
  simp_rw [D.coefficient_eq,pair_apply]
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support
    (f := fun g k ↦ D.translate 1 g (i x) k * j y k) (isCompact_univ (X := K))
  · exact ((D.continuous_extend 1 (i x) |>.comp
      ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst)).mul
        ((j y).continuous.comp continuous_snd)).continuousOn
  · intro _ k _ hk
    exact (hk (Set.mem_univ k)).elim

def supNorm : Seminorm ℂ E := (normSeminorm ℂ _).comp i.toLinearMap

omit [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K] in
theorem supNorm_continuous : Continuous (supNorm i) := i.continuous.norm

variable [dk.IsMulRightInvariant]

theorem cartan (k l : K) (r : Coord 1) (x : E) (y : U) :
    D.coefficient dk i j (k * D.a (r 0) * l) x y =
      ∫ t : K, ((D.projection dk).weight r t : ℂ) *
        i x (D.κ (t * D.a (r 0) * l)) * j y (t * k⁻¹) ∂dk := by
  rw [D.coefficient_eq, pair_apply, ← integral_mul_right_eq_self (μ := dk)
    (fun t : K ↦ ((D.projection dk).weight r t : ℂ) *
      i x (D.κ (t * D.a (r 0) * l)) * j y (t * k⁻¹)) k]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t ↦ ?_))
  simp only [translate,ContinuousMap.coe_mk,extend,one_mul,Projection.weight_eq,
    mul_inv_cancel_right,Subgroup.coe_mul,← mul_assoc,D.height_right]
  rfl

variable {R : G → Coord 1}
  (hR : ∀ g, ∃ k l : K, g = k * D.a (R g 0) * l)

include hR in
theorem radial (g : G) (x : E) (y : U) :
    ∃ f h : K → ℂ, (∀ t, ‖f t‖ ≤ supNorm i x) ∧ (∀ t, ‖h t‖ ≤ supNorm j y) ∧
      D.coefficient dk i j g x y =
        ∫ t, ((D.projection dk).weight (R g) t : ℂ) * f t * h t ∂dk := by
  obtain ⟨k,l,h⟩ := hR g
  refine ⟨fun t ↦ i x (D.κ (t * D.a (R g 0) * l)),fun t ↦ j y (t * k⁻¹),
    fun _ ↦ (i x).norm_coe_le_norm _,fun _ ↦ (j y).norm_coe_le_norm _,?_⟩
  exact (congrArg (fun a ↦ D.coefficient dk i j a x y) h).trans (D.cartan dk i j k l _ x y)

include hR in
theorem constant (x : E) (y : U) (hx : i x = 1) (hy : j y = 1) (g : G) :
    D.coefficient dk i j g x y = ((D.projection dk).phi (R g) : ℂ) := by
  obtain ⟨k,l,h⟩ := hR g
  exact (congrArg (fun a ↦ D.coefficient dk i j a x y) h).trans (by
    rw [D.cartan dk i j k l (R g),hx,hy]
    exact (D.projection dk).spherical _)

end BMSZ.Analysis.Principal.Model.Frame
