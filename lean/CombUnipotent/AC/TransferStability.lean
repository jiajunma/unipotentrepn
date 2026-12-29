import CombUnipotent.AC.TransferIdeals

/-! # Equivariance of right ideals under the two enveloping actions -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable (L : Type) [LieRing L] [LieAlgebra ℂ L]

theorem antipode_equivariant (g : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ]
    UniversalEnvelopingAlgebra ℂ L) (hg : ∀ z : L, ∃ z' : L, g (ι ℂ z) = ι ℂ z')
    (u : UniversalEnvelopingAlgebra ℂ L) :
    g (antipode L u) = antipode L (g u) := by
  have hu : u ∈ Algebra.adjoin ℂ (Set.range (ι ℂ : L →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ L)) := by
    rw [Counting.Continuation.AV.enveloping_generated]
    trivial
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨z,rfl⟩ := hu
    obtain ⟨w,hw⟩ := hg z
    rw [antipode_letter,map_neg,hw,antipode_letter]
  | algebraMap c => rw [antipode_scalar,AlgHom.commutes,antipode_scalar]
  | add u v _ _ hu hv => rw [map_add,map_add,hu,hv,map_add,map_add]
  | mul u v _ _ hu hv => rw [antipode_mul,map_mul,hu,hv,map_mul,antipode_mul]

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
  {W : Type} [Ring W] [Algebra ℂ W] (ρ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] W)
  (J K : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ L))

theorem map_incoming (g : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ L)
    (hg : ∀ z : L, ∃ z' : L, g (ι ℂ z) = ι ℂ z')
    (hJ : ∀ u ∈ J, g u ∈ K) (f : W →ₐ[ℂ] W) (e : ∀ u, f (ρ u) = ρ (g u))
    {x : W} (hx : x ∈ incoming ρ J) : f x ∈ incoming ρ K := by
  refine right_image f.toRingHom _ _ ?_ hx
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨g u,hJ u hu,by
    change ρ (antipode L (g u)) = f (ρ (antipode L u))
    rw [e,antipode_equivariant L g hg]⟩

variable {U : Type} [Ring U] [Algebra ℂ U] (μ : U →ₐ[ℂ] W)
  (hc : ∀ u v, Commute (μ u) (ρ v))

theorem map_transfer (f : W →ₐ[ℂ] W) (e : ∀ x ∈ incoming ρ J, f x ∈ incoming ρ K)
    (b : U →ₐ[ℂ] U) (hb : ∀ u, f (μ u) = μ (b u))
    {u : U} (hu : u ∈ transfer ρ J μ hc) : b u ∈ transfer ρ K μ hc := by
  rw [mem_transfer,← hb]
  exact e _ ((mem_transfer ρ J μ hc u).mp hu)

theorem fixed_incoming (b : U →ₐ[ℂ] U) (f : W →ₐ[ℂ] W) (hf : ∀ v, f (ρ v) = ρ v)
    (hb : ∀ u, f (μ u) = μ (b u)) {u : U} (hu : u ∈ transfer ρ J μ hc) :
    b u ∈ transfer ρ J μ hc := by
  exact map_transfer ρ J J μ hc f
    (fun _ hx ↦ map_incoming ρ J J (AlgHom.id _ _) (fun z ↦ ⟨z,rfl⟩)
      (fun _ h ↦ h) f hf hx) b hb hu

end

end BMSZ.AC.IdealTransfer
