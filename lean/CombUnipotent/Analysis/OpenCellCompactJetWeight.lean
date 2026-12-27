import CombUnipotent.Analysis.OpenCellCompactJetFrame

/-! # Uniform control of parabolic multipliers on compact sets -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure Derivative
open Induction Induction.Packing Kernel
variable {G H E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}

variable {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {S : Type*} [Group S] {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {ι : G →* H} {η : S →* H} {I₀ X₀ : Type*} [TopologicalSpace X₀]
  {Z : Type} [TopologicalSpace H] [TopologicalSpace S] [MeasurableSpace S]
  [FiniteDimensional ℝ D] {ds : Measure S} {θ : S → ℂ}
  {X Y₀ I : Type*} [TopologicalSpace X] [TopologicalSpace Y₀]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Group X]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {J₀ : Type*} {q : J₀ → T → H} {κ : X →* H}

variable {L : Type*} [AddCommGroup L] [Module ℂ L] [UniformSpace L]

variable {Z₀ : Type*} [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀]
  [FiniteDimensional ℝ Z₀]
  {Q₀ : Gram.Parabolic ι η κ} {Y : Gram.Witt Q₀ A B Z₀}
  {K : Picture M X} {pr : H → Y₀} {P : Bundle pr I V}

local instance : IsUniformAddGroup (fixed M.δ) := .comap (fixed M.δ).toAddSubgroup.subtype
variable [TopologicalSpace G] {P₀ : Set (ℝ → X)} {P₁ : Set (ℝ → H)} {P₂ : Set (ℝ → G)}

variable [IsTopologicalGroup H] [CompactSpace X]


omit [MeasurableSpace S] [FiniteDimensional ℝ D] in
theorem uniform_multiplier (Y : Blocks A B ι η)
    (hA : IsProperMap (graph A)) (hB : Continuous (graph B))
    (hi : Continuous ι) (hk : Continuous κ) (hη : IsProperMap η) (ht : Continuous θ)
    {D₀ : Set H} (hd : IsCompact D₀) (n : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ g s k, η s * (ι g⁻¹ * κ k) ∈ D₀ →
      ‖θ s‖ * height A g⁻¹ ^ n ≤ R := by
  let D₁ := (fun z : H × X ↦ z.1 * (κ z.2)⁻¹) '' (D₀ ×ˢ Set.univ)
  have hd₁ : IsCompact D₁ := (hd.prod isCompact_univ).image
    (continuous_fst.mul (hk.comp continuous_snd).inv)
  let c := fun m : D →L[ℝ] D ↦ Y.p.comp (m.comp Y.j)
  let f := fun h ↦ (c (B h⁻¹),Y.J (c (B h⁻¹)))
  have hc : Continuous (fun h ↦ c (B h⁻¹)) :=
    continuous_const.clm_comp (hB.snd.clm_comp continuous_const)
  have hf : Continuous f := hc.prodMk (Y.J.continuous.comp hc)
  let D₂ := graph A ⁻¹' (f '' D₁)
  have hd₂ : IsCompact D₂ := hA.isCompact_preimage (hd₁.image hf)
  let D₃ := η ⁻¹' ((fun z : H × G ↦ z.1 * ι z.2) '' (D₁ ×ˢ D₂))
  have hd₃ : IsCompact D₃ :=
    hη.isCompact_preimage ((hd₁.prod hd₂).image (continuous_fst.mul (hi.comp continuous_snd)))
  have hnorm : Continuous fun g ↦ height A g⁻¹ := continuous_const.add hA.continuous.snd.norm
  have hφ : Continuous fun z : G × S ↦ ‖θ z.2‖ * height A z.1⁻¹ ^ n :=
    (ht.comp continuous_snd).norm.mul ((hnorm.comp continuous_fst).pow n)
  obtain ⟨R,hR⟩ := (hd₂.prod hd₃).bddAbove_image hφ.continuousOn
  refine ⟨max 0 R,le_max_left _ _,fun g s k hk' ↦ ?_⟩
  have h₁ : η s * ι g⁻¹ ∈ D₁ := by
    refine ⟨⟨_,k⟩,⟨hk',Set.mem_univ k⟩,?_⟩
    simp only [mul_assoc,mul_inv_cancel,mul_one]
  have h₂ : g ∈ D₂ := by
    refine ⟨_,h₁,?_⟩
    simp only [f,c,mul_inv_rev,← map_inv ι,← map_inv η,inv_inv,Y.compress,graph,Y.adjoint]
  have h₃ : s ∈ D₃ := by
    refine ⟨⟨_,g⟩,⟨h₁,h₂⟩,?_⟩
    simp only [map_inv,mul_assoc,inv_mul_cancel,mul_one]
  exact le_max_of_le_right (hR ⟨⟨g,s⟩,⟨h₂,h₃⟩,rfl⟩)

namespace MatrixData
variable (R : MatrixData K Y ds θ q P L I₀ X₀ Z)
include R

theorem compact_bound [FiniteDimensional ℝ U]
    (hA : IsProperMap (graph A)) (hB : Continuous (graph B))
    (hi : Continuous ι) (hk : Continuous κ) (hη : IsProperMap η)
    (hχ : ∀ g, χ g * χ g = 1) {D₀ : Set H} (hd : IsCompact D₀)
    {p : Seminorm ℂ E} (hp : Continuous p) :
    ∃ (r : Seminorm ℂ E) (C : ℝ), Continuous r ∧ 0 ≤ C ∧
      ∀ (w : fixed M.δ) t, 0 ≤ t → (∀ k, r (K.ev 1 (M.target (κ k) w)) ≤ t) →
        ∀ h ∈ D₀, p (M.fib.ev h w.val) ≤ C*t := by
  obtain ⟨n,r,hr,he⟩ := R.moderate _ hp
  obtain ⟨C,hc,hC⟩ := uniform_multiplier Y.blocks hA hB hi hk hη R.character hd n
  refine ⟨r,C,hr,hc,fun w t ht hu h hh ↦ ?_⟩
  obtain ⟨g,k,s,rfl⟩ := Q₀.factor h
  rw [R.stabilizer,R.middle,map_smul_eq_mul,map_smul_eq_mul,quadratic_unitary _ hχ,one_mul]
  have hy := hu k
  rw [R.identity] at hy
  apply le_trans _ (mul_le_mul_of_nonneg_right (hC g s k hh) ht)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (he _ _).trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hy (pow_nonneg (height_pos _ _).le _)

end MatrixData

end Compact
end BMSZ.Analysis.OpenCell
