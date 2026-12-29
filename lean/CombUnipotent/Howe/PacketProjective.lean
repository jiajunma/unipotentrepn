import CombUnipotent.Howe.PacketPolar

/-!
# Hilbert control of projective tensor seminorms before passage to the quotient

Given one continuous seminorm on the completion, choose a product
bound on pure tensors. Reconstruct all terms in the first variable
using the same packets. The testing functional in the other variable
can be chosen afresh at every point, since its bound is uniform.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter OpenCell.Kernel OpenCell.Frechet
open scoped SchwartzMap InnerProductSpace
attribute [local instance] schwartz_poly CompletedTensor.polynormable

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y]
  [IsUniformAddGroup Y] (g : 𝓢(V,ℂ)) (hg : (∫ x, g x * g x) = 1)
  (q : 𝓢(V,ℂ) →L[ℂ] Y)

include hg

theorem packet_tensor {n : ℕ} (f : Fin n → 𝓢(V,ℂ)) (x : Fin n → X)
    (L : CompletedTensor Y X →L[ℂ] ℂ) :
    let G (z) := ∑ i, amplitude g (f i) z * L (pureTensor (q (packet g z)) (x i))
    Integrable G ∧ L (∑ i, pureTensor (q (f i)) (x i)) = ∫ z, G z := by
  let M (i : Fin n) : Y →L[ℂ] CompletedTensor Y X :=
    ⟨CompletedTensor.pure.flip (x i),continuous_pureTensor.comp
      (continuous_id.prodMk continuous_const)⟩
  let R (i) := L.comp ((M i).comp q)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun z ↦ amplitude g (f i) z * L (pureTensor (q (packet g z)) (x i))) :=
    ((packet_poly g).applied g (f i) (R i)).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ recover_linear g (f i) hg (R i)

variable [PolynormableSpace ℂ X]

theorem packet_projective (s : Seminorm ℂ (CompletedTensor Y X)) (hs : Continuous s) :
    ∃ (p : Seminorm ℂ X) (T : 𝓢(V,ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (V × V))) (C : ℝ),
      Continuous p ∧ 0 ≤ C ∧
      ∀ (n : ℕ) (f : Fin n → 𝓢(V,ℂ)) (x : Fin n → X) (r : ℝ),
        (∀ D : X →L[ℂ] ℂ, (∀ v, ‖D v‖ ≤ p v) → ‖∑ i, D (x i) • T (f i)‖ ≤ r) →
        s (∑ i, pureTensor (q (f i)) (x i)) ≤ r * C := by
  obtain ⟨u,p,hp⟩ := Projective.completed_product_bound hs
  obtain ⟨a,b,ha,hi,hb,he⟩ := ((packet_poly g).image q).envelope g u.val u.property
  obtain ⟨T,hT⟩ := hilbert_bound g hg a ha
  refine ⟨p.val,T,∫ z, b z,p.property,integral_nonneg hb,fun n f x r h ↦ ?_⟩
  obtain ⟨L,hL,hv⟩ := norming hs (∑ i, pureTensor (q (f i)) (x i))
  obtain ⟨hi',he'⟩ := packet_tensor g hg q f x L
  rw [← hv,he',← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono hi'.norm (hi.const_mul r)
  intro z
  refine packet_pure g f x L p.val p.property u.val
    (fun y v ↦ (hL _).trans (hp y v)) z (q (packet g z)) fun D hd ↦ ?_
  apply (he (∑ i, D (x i) • f i) z).trans
  apply mul_le_mul_of_nonneg_right _ (hb z)
  apply (hT _).trans
  rw [map_sum]
  simp only [map_smul]
  exact h D hd

end BMSZ.Analysis.Heisenberg.Kernel
