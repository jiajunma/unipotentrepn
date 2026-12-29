import CombUnipotent.Analysis.NativeFullRank
import CombUnipotent.Analysis.NativeTrace

/-! # Generating polynomial tensors by finitely many source vectors -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Analytic

open StarExact.Decay Symplectic Heisenberg Module

variable {G H E K ι V I : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {l : ℕ} (Ω : Heisenberg.Oscillator (G × H) l) (π : H →* (E →L[ℂ] E))
  [AddCommGroup V] [Module ℂ V] {φ : Pol ι →ₗ[ℂ] Model l}
  [Fintype I] [Group K] {i : K →* H}
  {P : Paths V H I} {D : Differential P π} {d : Coordinate V → Module.End ℂ (Pol ι)}

/-- A test for containment of the image that does not assume the testing
subspace is closed. The representation factor need only be compact finite. -/
theorem source_generators (a : HarishChandra.FiniteLength (π := π) i D)
    (hc : Function.Surjective P.coeff)
    (hm : ∀ p k, ∃ q, Symplectic.source Ω (i k) (φ p) = φ q)
    (hd : ∀ u p x, Analytic.pure Ω π (φ (d u p)) x + Analytic.pure Ω π (φ p) (D.act u x) = 0) :
    ∃ s : Finset E, (s : Set E) ⊆ finiteSpace i π ∧
      ∀ p x, x ∈ finiteSpace i π → Analytic.pure Ω π (φ p) x ∈
        ⨆ y ∈ s, LinearMap.range ((polynomial Ω π φ).flip y) := by
  obtain ⟨s, hs, gen⟩ := a.generators
  let U := ⨆ y ∈ s, LinearMap.range ((polynomial Ω π φ).flip y)
  let M := pairedInto (polynomial Ω π φ).flip U
  refine ⟨s, hs, fun p x hx ↦ (show x ∈ M from gen M ?_ ?_ ?_ hx) p⟩
  · intro k y hy q
    obtain ⟨r, hr⟩ := hm q k⁻¹
    change Analytic.pure Ω π (φ q) (π (i k) y) ∈ U
    have he := source_inv Ω π (i k⁻¹) (φ q) y
    rw [hr, map_inv i, inv_inv] at he
    rw [← he]
    exact hy r
  · apply (D.invariant_iff hc M).mp
    intro u y hy q
    change Analytic.pure Ω π (φ q) (D.act u y) ∈ U
    rw [eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans (hd u q y))]
    exact U.neg_mem (hy _)
  intro y hy q
  exact (le_iSup₂ (f := fun y _ ↦ LinearMap.range ((polynomial Ω π φ).flip y)) y
    (show y ∈ s from hy)) (LinearMap.mem_range_self _ q)

end BMSZ.Analysis.SectionTen.Moment.Fock.Analytic
