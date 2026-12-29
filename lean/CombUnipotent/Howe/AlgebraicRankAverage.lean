import CombUnipotent.Howe.AlgebraicWeight

/-!
# The averaged rank-one operator of a compact action

For fixed output vector w, the linear map with input z is the average
of the rank-one maps taking z to L(k⁻¹z) kw. The formula gives
equivariance even when z and w belong to different grades.
-/

noncomputable section
namespace BMSZ.AC.Orbits
open Module MeasureTheory Analysis.SectionTen.HarishChandra Analysis.SectionTen.Moment.Fock

variable {K X Y : Type} [Group K] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
  [Module ℂ Y] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable (dk : Measure K) [IsProbabilityMeasure dk]
  {π : K →* End ℂ X} (hπ : LocallyFinite π) (L : Dual ℂ X)

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem inverse_test (hπ : LocallyFinite π) (L : Dual ℂ X) (z : X) :
    Continuous fun k ↦ L (π k⁻¹ z) := ((hπ z).scalar L).comp continuous_inv

def column (z : X) : End ℂ X := weighted dk hπ (inverse_test hπ L z)

theorem column_apply (z w : X) (D : Dual ℂ X) :
    D (column dk hπ L z w) = ∫ k, L (π k⁻¹ z) * D (π k w) ∂dk :=
  weighted_formula dk _ _ _ _

def rankAverage (w : X) : End ℂ X where
  toFun z := column dk hπ L z w
  map_add' x y := by
    apply dual_ext
    intro D
    have hi (z) : Integrable (fun k ↦ L (π k⁻¹ z) * D (π k w)) dk :=
      ((inverse_test hπ L z).mul ((hπ w).scalar D)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [map_add,column_apply,add_mul,integral_add (hi x) (hi y)]
  map_smul' c z := by
    apply dual_ext
    intro D
    simp only [column_apply,map_smul,RingHom.id_apply,smul_eq_mul,mul_assoc,integral_const_mul]

set_option maxHeartbeats 650000 in
theorem rankAverage_action [dk.IsMulLeftInvariant] (a : K) (w z : X) :
    rankAverage dk hπ L w (π a z) = π a (rankAverage dk hπ L w z) := by
  apply dual_ext
  intro D
  change D (column dk hπ L (π a z) w) = (D.comp (π a)) (column dk hπ L z w)
  rw [column_apply,column_apply,← integral_mul_left_eq_self
    (fun k ↦ L (π k⁻¹ (π a z)) * D (π k w)) a]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k ↦ ?_
  change L ((π (a*k)⁻¹ * π a) z) * D (π (a*k) w) =
    L (π k⁻¹ z) * D ((π a * π k) w)
  rw [← map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,← map_mul]

theorem rankAverage_mem {W : Submodule ℂ X} (hw : ∀ k x, x ∈ W → π k x ∈ W)
    {w : X} (h : w ∈ W) (z : X) : rankAverage dk hπ L w z ∈ W := by
  apply mean_mem dk (τ := fun k ↦ L (π k⁻¹ z) • π k) (hπ.weight (inverse_test hπ L z)) w W
  exact fun k ↦ W.smul_mem _ (hw k _ h)

include hπ in
theorem exists_column [dk.IsMulRightInvariant] (v : X)
    [FiniteDimensional ℂ (orbit π v)] : ∃ D : Dual ℂ X, column dk hπ D v v = v := by
  have hc : weakContinuous π := fun x l ↦ (hπ x).scalar l
  obtain ⟨D,hD⟩ := reproduce π v hc dk
  exact ⟨D,dual_ext fun l ↦ (column_apply dk hπ D v v l).trans (hD l).symm⟩

end BMSZ.AC.Orbits
