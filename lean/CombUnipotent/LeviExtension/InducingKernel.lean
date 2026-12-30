import CombUnipotent.LeviExtension.BlockKernel
import CombUnipotent.LeviExtension.BlockDivision
import CombUnipotent.LeviExtension.InducingKernelSum
import CombUnipotent.LeviExtension.InducingProjections

/-! # The saturated kernel on the inducing axis -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y X : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    [AddCommGroup X] [Module ℂ X] {F : ℕ → End ℂ Y} {P : Submodule Plane Y}
    {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)]
    {π : ∀ j, Y →ₗ[Plane] (ι j → Plane)} {b : ∀ j, (ι j → Plane) →ₗ[Plane] Y}
    {r : ∀ j, ι j → ℕ}

/-- The whole kernel is killed in the quotient by a power of the surviving
parameter, with the exponent allowed to depend on the vector. -/
theorem kernel_inducing_axis (a : Y →ₗ[ℂ] X) (c : ∀ j, X →ₗ[ℂ] (ι j → ℂ))
    (hf : ∀ j n y, π j (F n y) = piece (r j) n (π j y))
    (hc : ∀ j y i, MvPolynomial.eval ![1,0] (π j y i) = c j (a y) i)
    (hs : ∀ y, ∃ n, ∑ k ∈ Finset.range n, F k y = y)
    (hS : ∀ y, ∃ S : Finset J, ∑ j ∈ S, b j (π j y) = y)
    (hb : ∀ j y, y ∈ P → b j (π j y) ∈ P)
    (h : ∀ j, Both (π j) P) (x : Y) (hx : x ∈ P)
    (he : inducingCoefficients F a x = 0) :
    ∃ (n : ℕ) (y : Y), y ∈ P ∧ Columns.s • y = t ^ n • x := by
  obtain ⟨S,hxS⟩ := hS x
  suffices ∃ (n : ℕ) (y : Y), y ∈ P ∧
      Columns.s • y = t ^ n • ∑ j ∈ S, b j (π j x) by
    rwa [hxS] at this
  refine kernel_sum S (fun j ↦ b j (π j x)) ?_
  intro j _
  obtain ⟨z,hz⟩ := block_division (π j x)
    (inducing_vanish a (π j) (r j) (c j) (hf j) (hc j) hs he)
  obtain ⟨n,hn⟩ := block_kernel (b j) (h j) (hb j) hx hz
  exact ⟨n,_,hn,by rw [smul_comm Columns.s,← map_smul,hz]⟩

end BMSZ.Theory.LeviExtension.CompactLift
