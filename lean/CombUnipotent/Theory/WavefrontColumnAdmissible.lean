import CombUnipotent.Theory.WavefrontColumnShifts

/-! # A common finite-dimensional range from ordinary compact admissibility -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {P K : Subgroup G} {dp : Measure P}
    {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace ℂ E] [T2Space E]
    {W : P →* (E →L[ℂ] E)} {f : G → ℂ}
    {ρ : Action G} (e : G → ρ.V →L[ℂ] E)
    (hr : ∀ h g y, e g (ρ.act h y) = e (g*h) y)
    (he : ∀ y z, (∀ g, e g y = e g z) → y = z)
    {T : K → E → ρ.V}
    (r : ∀ t x h, Frechet.Represents dp (vector W f t.val x h) (e h (T t x)))

include he hr r in
theorem finite_range (ha : Admissible K ρ)
    (D : Samples (fun g ↦ fun k : K ↦ f (k.val⁻¹*g))) :
    ∃ Z : Submodule ℂ ρ.V, FiniteDimensional ℂ Z ∧ ∀ t x, T t x ∈ Z := by
  let V := Submodule.span ℂ (Set.range D.b)
  have hv : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range D.b)
  obtain ⟨Z,hz,h⟩ := ha V hv
  refine ⟨Z,hz,fun t x ↦ h _ (fun L ↦ ?_)⟩
  have e' : (fun k : K ↦ L (ρ.act k.val (T t x))) =
      ∑ i, L (ρ.act (D.s i).val (T t x)) • D.b i := by
    funext k
    rw [left_shift e hr he r D t x k]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_apply,Pi.smul_apply,mul_comm]
  rw [e']
  exact V.sum_mem fun i _ ↦ V.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
