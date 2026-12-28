import CombUnipotent.Theory.GoodOscillatorWord

/-! # Local coordinates from the skew part of a defining matrix -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.OpenCell.Compact
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.Moment Analysis.Polar.Lie
open scoped Matrix.Norms.Operator
open NormedSpace ContinuousLinearMap

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
  [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M]
  (T : G →* M) (V : Submodule ℝ M)

/-- Its derivative is the identity at the identity. On a classical group
its value is in the real Lie algebra. -/
def skew (x : M) : M := (2 : ℝ)⁻¹ • (x - Ring.inverse x)

omit [FiniteDimensional ℝ M] in
theorem skew_one : skew (1 : M) = 0 := by simp [skew]

theorem skew_derivative :
    HasStrictFDerivAt (skew : M → M) (ContinuousLinearMap.id ℝ M) 1 := by
  have := FiniteDimensional.completeSpace ℝ M
  have hd := hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (1 : Mˣ)
  apply (((hasStrictFDerivAt_id (𝕜 := ℝ) (1:M)).sub hd).const_smul
    (2:ℝ)⁻¹).congr_fderiv
  ext x
  simp only [smul_apply,add_apply,id_apply,mulLeftRight_apply,
    inv_one,Units.val_one,mul_one,one_mul,sub_neg_eq_add,← two_smul ℝ]
  rw [inv_smul_smul₀ (by norm_num)]

theorem skew_injective :
    ∃ U ∈ 𝓝 (1:M), Set.InjOn (skew : M → M) U := by
  have := FiniteDimensional.completeSpace ℝ M
  have hd : HasStrictFDerivAt (skew : M → M)
      (ContinuousLinearEquiv.refl ℝ M).toContinuousLinearMap 1 := skew_derivative
  exact ⟨_,hd.mem_toOpenPartialHomeomorph_source |> (hd.toOpenPartialHomeomorph _).open_source.mem_nhds,
    (hd.toOpenPartialHomeomorph _).injOn⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] [FiniteDimensional ℝ M] in
theorem skew_formula (g : G) : skew (T g) = (2:ℝ)⁻¹ • (T g - T g⁻¹) := by
  let u : Mˣ := ⟨T g,T g⁻¹,by rw [← map_mul,mul_inv_cancel,map_one],
    by rw [← map_mul,inv_mul_cancel,map_one]⟩
  rw [skew,show Ring.inverse (T g) = T g⁻¹ from Ring.inverse_unit u]

theorem skew_frame (hc : Continuous T) (hk : {g | T g = 1}.Finite)
    (hr : ∀ g, T g - T g⁻¹ ∈ V) {u : V → G} (hu : u 0 = 1)
    (hd : HasStrictFDerivAt (T ∘ u) V.subtypeL 0) :
    Nonempty (Extension.MatrixFrame (skew ∘ T) u) := by
  obtain ⟨p,hp⟩ := Cayley.projection V
  obtain ⟨U,hU,h⟩ := skew_injective (M := M)
  obtain ⟨s,hs,hin⟩ := Cayley.local_inj hk
  refine ⟨⟨p,ContinuousLinearEquiv.refl ℝ V,?_,?_⟩⟩
  · have ht : Tendsto T (𝓝 1) (𝓝 1) := by simpa using hc.tendsto 1
    have hm (g) : skew (T g) ∈ V := by rw [skew_formula]; exact V.smul_mem _ (hr _)
    refine ⟨_,inter_mem (ht hU) hs,fun x hx y hy he ↦ hin hx.2 hy.2 (h hx.1 hy.1 ?_)⟩
    exact congrArg Subtype.val ((hp ⟨_,hm x⟩).symm.trans (he.trans (hp ⟨_,hm y⟩)))
  have hs : HasStrictFDerivAt (skew : M → M) (ContinuousLinearMap.id ℝ M) ((T ∘ u) 0) := by
    rw [Function.comp_apply,hu,map_one]
    exact skew_derivative
  have hh := p.comp_hasStrictFDerivAt (hs.comp 0 hd)
  rw [id_comp,Cayley.proj_eq V p hp] at hh
  exact hh

end BMSZ.Theory.GoodOscillator
