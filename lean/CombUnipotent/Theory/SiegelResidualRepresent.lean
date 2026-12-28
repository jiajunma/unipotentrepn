import CombUnipotent.Theory.SiegelFrobeniusSigns
import CombUnipotent.Theory.GoodIntegralCompactSeries

/-! # Transposition with a possibly degenerate input pairing -/

noncomputable section

namespace BMSZ.Theory.SiegelResidual
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius MeasureTheory

variable {G X Y W : Type} [Group G] [MeasurableSpace G] {μ : Measure G} {T : Set (G → ℂ)}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  {π : G → X →L[ℂ] X} {σ : G → Y →L[ℂ] Y} {ρ : G → W →L[ℂ] W}
  {C : Pairing W Y} {B : Pairing W X}

/-- Factorization in the principal series and smoothing against a fixed
smooth dual suffice even when the source pairing has a large radical. -/
theorem represent (c : Paired ρ σ C)
    (hc : Continuous (fun z : W × X ↦ B z.1 z.2))
    (ha : ∀ g w x, B w (π g x) = B (ρ g⁻¹ w) x)
    (hf : OpenCell.Factorization μ T (fun g ↦ π g))
    (hs : OpenCell.Smoothing μ T (fun g ↦ ρ g) C.flip) :
    ∃ p : X →ₗ[ℂ] Y, ∀ w x, C w (p x) = B w x := by
  have rep (x : X) : ∃ y, ∀ w, C w y = B w x := by
    obtain ⟨n,f,v,hv,hx⟩ := hf x
    let L (i : Fin n) : W →L[ℂ] ℂ :=
      ⟨B.flip (v i),hc.comp (continuous_id.prodMk continuous_const)⟩
    choose y hy using fun i ↦ hs (f i) (hv i) (L i)
    refine ⟨∑ i, y i,fun w ↦ ?_⟩
    let J : X →L[ℂ] ℂ := ⟨B w,hc.comp (continuous_const.prodMk continuous_id)⟩
    change C w (∑ i, y i) = J x
    rw [map_sum,hx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change C.flip (y i) w = ∫ g, f i g * B w (π g (v i)) ∂μ
    simp_rw [ha]
    exact hy i w
  choose p hp using rep
  refine ⟨⟨⟨p,?_⟩,?_⟩,fun w x ↦ hp x w⟩
  · intro x y
    apply c.ext
    intro w
    simp only [map_add,hp]
  · intro a x
    change p (a • x) = a • p x
    apply c.ext
    intro w
    simp only [map_smul,hp]

open Filter Topology

theorem transpose [IsTopologicalAddGroup X] [FirstCountableTopology X]
    [ContinuousSMul ℂ X] [BaireSpace X]
    [IsTopologicalAddGroup Y] [FirstCountableTopology Y] [ContinuousSMul ℂ Y]
    (hy : @CompleteSpace Y (IsTopologicalAddGroup.rightUniformSpace _))
    (c : Paired ρ σ C) (hc : Continuous (fun z : W × X ↦ B z.1 z.2))
    (ha : ∀ g w x, B w (π g x) = B (ρ g⁻¹ w) x)
    (hf : OpenCell.Factorization μ T (fun g ↦ π g))
    (hs : OpenCell.Smoothing μ T (fun g ↦ ρ g) C.flip) :
    ∃ p : X →L[ℂ] Y, (∀ w x, C w (p x) = B w x) ∧
      ∀ g x, p (π g x) = σ g (p x) := by
  obtain ⟨p,hp⟩ := represent c hc ha hf hs
  let : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  have h : Continuous p := by
    apply continuous_of_graph p
    intro x y z hz hy'
    apply c.ext
    intro w
    have hx : Tendsto (fun n ↦ B w (z n)) atTop (𝓝 (B w x)) :=
      (hc.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hz
    have ht : Tendsto (fun n ↦ C w (p (z n))) atTop (𝓝 (C w y)) :=
      (c.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hy'
    simp_rw [hp] at ht
    exact (hp w x).trans (tendsto_nhds_unique hx ht)
  refine ⟨⟨p,h⟩,hp,fun g x ↦ ?_⟩
  change p (π g x) = σ g (p x)
  apply c.ext
  intro w
  rw [c.adjoint,hp,hp,ha]

end BMSZ.Theory.SiegelResidual
