import CombUnipotent.Analysis.OpenCellClosureDense

/-! # From the Hilbert estimate to the closed image theorem -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
variable {H D A U : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  {π : H → D →L[ℂ] D} {σ : H → A →L[ℂ] A} {ρ : H → U →L[ℂ] U}
  {B : Pairing D A} {C : Pairing D U} {φ : A →L[ℂ] U}
variable [PolynormableSpace ℂ A] [PolynormableSpace ℂ U]
  [FirstCountableTopology U] [CompleteSpace U] [T2Space U]

variable {V : Set (ℝ → H)} {q : Seminorm ℂ A}

omit [Group H] [PolynormableSpace ℂ A] [IsUniformAddGroup A] in
theorem SmoothTopology.bound (h : SmoothTopology σ V q)
    (hρ : WeakOn ρ V) (he : ∀ g x, φ (σ g x) = ρ g (φ x))
    {s : Seminorm ℂ U} (hs : Continuous s) (h₀ : ∀ x, q x ≤ s (φ x))
    (p : Seminorm ℂ A) (hp : Continuous p) :
    ∃ r : Seminorm ℂ U, Continuous r ∧ ∀ x, p x ≤ r (φ x) := by
  obtain ⟨n,T,c₀,hc,hw,ht⟩ := h.out p hp
  choose R hr using fun l ↦ (hw l).transfer hρ he
  let y (l : Fin n) := s.comp (R l).toLinearMap
  let t := Finset.univ.sup y
  have ht' : Continuous t := Seminorm.continuous_finsetSup fun l _ ↦
    hs.comp (R l).continuous
  let r := t.comp (((c₀:ℝ):ℂ) • (LinearMap.id : U →ₗ[ℂ] U))
  refine ⟨r, ht'.comp (continuous_const.smul continuous_id),fun x ↦ ?_⟩
  change p x ≤ t ((c₀:ℂ) • φ x)
  rw [map_smul_eq_mul,Complex.norm_real,Real.norm_of_nonneg hc]
  apply ht _ _ (apply_nonneg _ _)
  intro l
  apply (h₀ _).trans
  rw [hr]
  exact show y l (φ x) ≤ t (φ x) from Seminorm.le_def.mp (Finset.le_sup (Finset.mem_univ l)) _

omit [Group H] in
theorem SmoothTopology.uniform (h : SmoothTopology σ V q)
    (hρ : WeakOn ρ V) (he : ∀ g x, φ (σ g x) = ρ g (φ x))
    {s : Seminorm ℂ U} (hs : Continuous s) (h₀ : ∀ x, q x ≤ s (φ x)) :
    IsUniformInducing φ := by
  have ht : Tendsto id (comap φ (𝓝 (0 : U))) (𝓝 (0 : A)) := by
    rw [(PolynormableSpace.withSeminorms ℂ A).tendsto_nhds]
    rintro ⟨p,hp⟩ ε hε
    obtain ⟨r,hr,hb⟩ := h.bound hρ he hs h₀ p hp
    have hm : Tendsto (r ∘ φ) (comap φ (𝓝 (0 : U))) (𝓝 (0:ℝ)) :=
      (hr.tendsto' 0 0 (map_zero r)).comp tendsto_comap
    filter_upwards [hm.eventually (gt_mem_nhds hε)] with x hx
    simp only [sub_zero,id_eq]
    exact lt_of_le_of_lt (hb x) hx
  have he' : comap φ (𝓝 (0 : U)) = 𝓝 (0 : A) := le_antisymm
    (by simpa only [Tendsto,map_id] using ht)
    (tendsto_iff_comap.mp (φ.continuous.tendsto' _ _ (map_zero φ)))
  constructor
  rw [uniformity_eq_comap_nhds_zero_swapped,uniformity_eq_comap_nhds_zero_swapped,
    ← he',comap_comap,comap_comap]
  simp only [Function.comp_def,map_sub]

end Closure
end BMSZ.Analysis.OpenCell
