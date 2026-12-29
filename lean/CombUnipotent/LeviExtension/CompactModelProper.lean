import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzCompact

/-! # Properness of the joint scalar test on the actual blocks -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.OpenCell.Kernel Metric
open scoped Classical

variable {G S H K : Type} [Group G] [Group S] [Group H] [Group K]
    {ι : G →* H} {η : S →* H} {i : K →* H}

/-- Argument of the original scalar sample. The product order is
fixed by first averaging over the small parabolic, then over the
smaller group. -/
def chartArgument (i : K →* H) (ι : G →* H) (η : S →* H)
    (x : K × G × S) : H :=
  (i x.1)⁻¹ * (ι x.2.1 * η x.2.2)

theorem chartArgument_inverse (k : K) (g : G) (s : S) :
    (chartArgument i ι η (k,g,s))⁻¹ = argument ι η i g k s := by
  simp only [chartArgument,argument,mul_inv_rev,inv_inv,map_inv,mul_assoc]

variable [TopologicalSpace G] [TopologicalSpace S] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [TopologicalSpace K] [CompactSpace K]

theorem chartArgument_proper [FirstCountableTopology H]
    {U D : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {A : G → U →L[ℝ] U} {B : H →* (D →L[ℝ] D)}
    (P : Blocks A B ι η) (hp : IsProperMap (graph B))
    (hi : Continuous i) (hg : IsProperMap ι) (hs : IsProperMap η) :
    IsProperMap (chartArgument i ι η) := by
  have hc : Continuous (chartArgument i ι η) :=
    (hi.comp continuous_fst).inv.mul
      ((hg.continuous.comp continuous_snd.fst).mul (hs.continuous.comp continuous_snd.snd))
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc,fun Y hY ↦ ?_⟩
  obtain ⟨R,hR⟩ := (hY.image (size_continuous hp)).bddAbove
  obtain ⟨C,hC,hg'⟩ := P.bounded
  obtain ⟨M,L,hM,hL,h⟩ := P.compact_bound hp hi
  have h₁ := (hp.comp hg).isCompact_preimage (isCompact_closedBall 0 (C*(M*R)))
  have h₂ := (hp.comp hs).isCompact_preimage (isCompact_closedBall 0 (L * R^2))
  apply (isCompact_univ.prod (h₁.prod h₂)).of_isClosed_subset (hY.isClosed.preimage hc)
  rintro ⟨k,g,s⟩ hx
  have ha : size B (argument ι η i g k s) ≤ R := by
    rw [← chartArgument_inverse, size_inv]
    exact hR (Set.mem_image_of_mem _ hx)
  have hv (y : H) : ‖graph B y‖ ≤ size B y := le_add_of_nonneg_left zero_le_one
  refine ⟨Set.mem_univ _,?_,?_⟩
  · rw [Set.mem_preimage,mem_closedBall,dist_zero_right,Function.comp_apply]
    exact (hv _).trans ((hg' g).trans (mul_le_mul_of_nonneg_left
      ((h g k s).1.trans (mul_le_mul_of_nonneg_left ha hM)) hC))
  · rw [Set.mem_preimage,mem_closedBall,dist_zero_right,Function.comp_apply]
    exact (hv _).trans ((h g k s).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (size_pos B _).le ha 2) hL))

end BMSZ.Theory.LeviExtension
