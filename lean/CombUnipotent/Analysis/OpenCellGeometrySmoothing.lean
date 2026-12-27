import CombUnipotent.Analysis.OpenCellGeometrySection

/-! # Lemma 7.8 for smooth Fréchet models -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual

variable {H D A U : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  {π : H → D →L[ℂ] D} {σ : H → A →L[ℂ] A} {ρ : H → U →L[ℂ] U}
  {B : Pairing D A} {C : Pairing D U} {φ : A →L[ℂ] U}

variable [ContinuousSMul ℂ A] [ContinuousSMul ℂ U] [FirstCountableTopology A]
  [FirstCountableTopology U] [CompleteSpace A] [CompleteSpace U] [T2Space U]

theorem paired_equiv (b : Paired π σ B) (c : Paired π ρ C)
    (hφ : ∀ x a, C x (φ a) = B x a) (hs : Function.Surjective φ) :
    ∃ e : A ≃L[ℂ] U, (∀ a, e a = φ a) ∧ ∀ g a, e (σ g a) = ρ g (e a) := by
  have := frechet_baire U
  have ho := open_of_surjective φ hs
  let e := LinearEquiv.ofBijective φ.toLinearMap ⟨b.injective φ.toLinearMap hφ,hs⟩
  have he : Continuous e.symm := by
    apply (ho.isQuotientMap φ.continuous hs).continuous_iff.mpr
    rw [show e.symm ∘ φ = id from funext fun x ↦ e.symm_apply_apply x]
    exact continuous_id
  exact ⟨⟨e,φ.continuous,he⟩,fun _ ↦ rfl,b.equivariant c φ.toLinearMap hφ⟩

variable [MeasurableSpace H] {dg : Measure H} {test : Set (H → ℂ)}

/-- Neither injectivity, equivariance, nor an open mapping theorem is an
input. Factorization and smoothing need only hold in the indicated direction. -/
theorem frechet_smoothing (b : Paired π σ B) (c : Paired π ρ C)
    (hφ : ∀ x a, C x (φ a) = B x a)
    (hd : Factorization dg test (fun g ↦ ρ g))
    (hs : Smoothing dg test (fun g ↦ π g) B.flip) :
    ∃ e : A ≃L[ℂ] U, (∀ a, e a = φ a) ∧ ∀ g a, e (σ g a) = ρ g (e a) := by
  obtain ⟨j,hj⟩ := c.compare b hd hs
  exact paired_equiv b c hφ fun u ↦ ⟨j u,c.ext (fun x ↦ (hφ x _).trans (hj x u))⟩

end BMSZ.Analysis.OpenCell
