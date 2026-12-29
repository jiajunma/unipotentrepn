import CombUnipotent.Howe.DyadicBound
import CombUnipotent.Howe.SmoothKernel

/-!
# Continuity on the image from polynomial comparison

A cofinal family of controlled seminorms suffices. The comparison yields
the inverse uniformity as well as the topology, hence closedness of the
image for complete domains and separated codomains.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Filter Topology

variable {G E F : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ E]
  {π : G →* (E →L[ℂ] E)} {σ : G →* (F →L[ℂ] F)}
  {n : ℕ} {D : Fin n → E →L[ℂ] E} {B : Fin n → F →L[ℂ] F}

theorem induced_topology (T : E →L[ℂ] F) (hc : Cofinal π)
    (p : Controlled σ) (h : ∀ q : Controlled π, PowerBound T p q D)
    (S : Smoothing π D) (R : Smoothing σ B)
    (he : ∀ h x, T (S.A h x) = R.A h (T x)) : IsUniformInducing T := by
  have ht : Tendsto id (comap T (𝓝 (0 : F))) (𝓝 (0 : E)) := by
    rw [(PolynormableSpace.withSeminorms ℂ E).tendsto_nhds]
    rintro ⟨u,hu⟩ ε hε
    obtain ⟨q,hq⟩ := hc u hu
    obtain ⟨r,hr,C,_,hb⟩ := dyadic_bound (h q) S R he
    have hm : Tendsto (fun x ↦ C * r (T x)) (comap T (𝓝 (0 : F))) (𝓝 (0:ℝ)) := by
      simpa only [Function.comp_def, mul_zero] using
        (((hr.tendsto' 0 0 (map_zero r)).comp (tendsto_comap (f := T))).const_mul C)
    filter_upwards [hm.eventually (gt_mem_nhds hε)] with x hx
    simp only [sub_zero,id_eq]
    exact lt_of_le_of_lt ((hq x).trans (hb x)) hx
  have h₀ : comap T (𝓝 (0 : F)) = 𝓝 (0 : E) :=
    le_antisymm (by simpa only [Tendsto, map_id] using ht)
      (tendsto_iff_comap.mp (T.continuous.tendsto' _ _ (map_zero T)))
  constructor
  rw [uniformity_eq_comap_nhds_zero_swapped, uniformity_eq_comap_nhds_zero_swapped,
    ← h₀, comap_comap, comap_comap]
  simp only [Function.comp_def, map_sub]

variable [IsTopologicalGroup G]
  [PolynormableSpace ℂ F] [FirstCountableTopology E] [FirstCountableTopology F]
  [CompleteSpace E] [CompleteSpace F] [T2Space E] [T2Space F]
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

theorem closed_range_of_power (c : Coordinates G A n)
    (T : E →L[ℂ] F) (he : ∀ g x, T (π g x) = σ g (T x))
    (hc : Cofinal π) (hf : Cofinal σ)
    (hs : ∀ x, Continuous fun g ↦ π g x) (ht : ∀ y, Continuous fun g ↦ σ g y)
    (hd : ∀ j, Generates π (c.d j) (D j)) (hb : ∀ j, Generates σ (c.d j) (B j))
    (p : Controlled σ) (h : ∀ q : Controlled π, PowerBound T p q D) :
    IsClosed (Set.range T) := by
  have hu := induced_topology T hc p h (smoothing c hs hd hc) (smoothing c ht hb hf)
    (fun r x ↦ (Window.unit c).natural hs ht T he r (profile n 1 one_pos).f x)
  exact hu.isComplete_range.isClosed

end BMSZ.Howe.Scale
