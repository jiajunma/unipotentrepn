import CombUnipotent.Theory.GoodIntegralSourceCharacter

/-! # Scalar restrictions of vector sections on compact sets -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional

variable {H S I Y₀ V : Type} [Group H] [TopologicalSpace H] [Group S]
  [TopologicalSpace Y₀] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {η : S →* H} {θ : S → ℂ} {P : Bundle pr I V}

variable {D F L T J : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [AddCommGroup L] [Module ℂ L] [UniformSpace L] [IsUniformAddGroup L]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {B : H →* (D →L[ℝ] D)} [MeasurableSpace S] {ds : Measure S}
  {q : J → T → H} {v : F → H → ℂ}

variable {G E W : Type} [Group G]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}

/-- Scalar coordinates on compact sets come from the scalar induction.
This allows arbitrary growth of a smooth section along noncompact orbits. -/
def Localizes (M : Induction.Model H H F W χ ρ) : Prop :=
  ∀ (w : W) (l : E →L[ℂ] ℂ) (C : Set H), IsCompact C →
    ∃ f : F, ∀ y ∈ C, M.value f y = l (M.fib.ev y w)

/-- A weakly smooth section of the given bundle in its local trivializations. -/
def BundleSections (M : Induction.Model H H F W χ ρ) (P : Bundle pr I V) : Prop :=
  ∀ (w : W) (l : E →L[ℂ] ℂ), P.Smooth (fun y ↦ l (M.fib.ev y w))

variable (Z : Source L B η ds θ q M.value)

include Z in
omit [IsUniformAddGroup L] in
theorem Localizes.equivariant [MeasurableMul S] [ds.IsMulLeftInvariant]
    [IsUniformAddGroup E] [T2Space E] (h : Localizes M) (Q : Cosets P η θ)
    (w : W) (s : S) (y : H) :
    θ s • M.fib.ev (η s⁻¹ * y) w = M.fib.ev y w := by
  have := SectionTen.Moment.separating (X := E)
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  obtain ⟨f,hf⟩ := h w l {η s⁻¹ * y,y} ((Set.finite_singleton y).insert _).isCompact
  rw [map_smul,smul_eq_mul,← hf _ (Set.mem_insert _ _),← hf y (by simp)]
  exact averaged_character Z Q s f y

omit [Group H] [TopologicalSpace H] [IsUniformAddGroup F] in
theorem contains_local [T2Space Y₀] [FiniteDimensional ℝ V] {ev : H → F →L[ℂ] ℂ}
    (h : P.Contains ev) {f : H → ℂ} (hf : P.Smooth f)
    {C : Set Y₀} (hc : IsCompact C) :
    ∃ u, ∀ y, pr y ∈ C → ev y u = f y := by
  have hr : Realizes P ev :=
    fun i g hg hd ↦ h _ (P.smooth_extension i hg hd) (P.supported i _ hg)
  let U := fun i ↦ interior {y | bump P i y = 1}
  have hU : C ⊆ ⋃ i, U i := by
    intro y _
    obtain ⟨i,hi⟩ := P.cover_bumps y
    refine Set.mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hi] with v hv
    have hm : v ∈ P.U i.1 := by
      by_contra hn
      simp [Bundle.cutoff,hn] at hv
    simp [Bundle.cutoff,hm] at hv
    simp [bump,Bundle.cutoff,hm,hv]
  obtain ⟨J,hJ⟩ := hc.elim_finite_subcover U (fun _ ↦ isOpen_interior) hU
  obtain ⟨u,hu⟩ := hr.finite hf J
  refine ⟨u,fun y hy ↦ ?_⟩
  obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp (hJ hy)
  have hb : bump P i (pr y) = 1 := interior_subset hi'
  rw [hu,Finset.prod_eq_zero hi (by rw [hb,sub_self]),sub_zero,one_mul]

theorem BundleSections.localizes [T2Space Y₀] [FiniteDimensional ℝ V]
    (h : BundleSections M P) (hpr : Continuous pr)
    {ev : H → F →L[ℂ] ℂ} (he : ∀ y f, ev y f = M.value f y) (hc : P.Contains ev) :
    Localizes M := by
  intro w l C hC
  obtain ⟨f,hf⟩ := contains_local hc (h w l) (hC.image hpr)
  exact ⟨f,fun y hy ↦ (he _ _).symm.trans (hf y (Set.mem_image_of_mem pr hy))⟩

end Directional

end BMSZ.Theory.GoodIntegral
