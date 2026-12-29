import CombUnipotent.AC.TransferAntipode
import CombUnipotent.AC.TransferRight

/-! # The right ideal and its two-sided inverse image -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
  {W : Type} [Ring W] [Algebra ℂ W]
  (ρ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] W)

variable (J : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ L))

/-- The right ideal of incoming relations. A typical product is ρ(Sj)w. -/
def incoming : Submodule Wᵐᵒᵖ W :=
  Submodule.span Wᵐᵒᵖ ((ρ ∘ antipode L) '' (J : Set _))

theorem incoming_mem {u : UniversalEnvelopingAlgebra ℂ L} (hu : u ∈ J) :
    ρ (antipode L u) ∈ incoming ρ J :=
  Submodule.subset_span ⟨u,hu,rfl⟩

theorem incoming_mul {x : W} (h : x ∈ incoming ρ J) (w : W) : x*w ∈ incoming ρ J :=
  (incoming ρ J).smul_mem (MulOpposite.op w) h

theorem incoming_left (u : W) (hc : ∀ v, Commute u (ρ v))
    {x : W} (hx : x ∈ incoming ρ J) : u*x ∈ incoming ρ J := by
  apply right_left _ _ _ hx
  rintro _ ⟨v,_,rfl⟩
  exact hc _

variable {U : Type} [Ring U] [Algebra ℂ U] (μ : U →ₐ[ℂ] W)
  (hc : ∀ u v, Commute (μ u) (ρ v))

/-- Inverse image of the incoming right ideal by a commuting action. -/
def transfer (hc : ∀ u v, Commute (μ u) (ρ v)) : TwoSidedIdeal U :=
  TwoSidedIdeal.mk' {x | μ x ∈ incoming ρ J}
    (by simpa only [Set.mem_setOf_eq,map_zero] using (incoming ρ J).zero_mem)
    (by
      intro x y hx hy
      change μ (x+y) ∈ incoming ρ J
      rw [map_add]
      exact (incoming ρ J).add_mem hx hy)
    (by
      intro x hx
      change μ (-x) ∈ incoming ρ J
      rw [map_neg]
      exact (incoming ρ J).neg_mem hx)
    (by
      intro x y hy
      change μ (x*y) ∈ incoming ρ J
      rw [map_mul]
      exact incoming_left ρ J (μ x) (hc x) hy)
    (by
      intro x y hx
      change μ (x*y) ∈ incoming ρ J
      rw [map_mul]
      exact incoming_mul ρ J hx _)

theorem mem_transfer (u : U) :
    u ∈ transfer ρ J μ hc ↔ μ u ∈ incoming ρ J := by
  rw [transfer,TwoSidedIdeal.mem_mk']
  rfl

theorem transfer_top :
    transfer ρ ⊤ μ hc = ⊤ := by
  apply top_unique
  intro u _
  rw [mem_transfer]
  have h := incoming_mem ρ ⊤ (u := 1) (by trivial)
  rw [antipode_one,map_one] at h
  simpa only [one_mul] using incoming_mul ρ ⊤ h (μ u)

end BMSZ.AC.IdealTransfer
