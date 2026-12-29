import CombUnipotent.Analysis.NativeRotation

/-! # Compact pullbacks on the two moment maps -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Chart

open Module MvPolynomial BMSZ.ClassicalSpace

variable {ι V W K : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] [Fintype ι]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  (C : Chart P Q α β) [Group K] [TopologicalSpace K] (r : PolynomialMotion K ι)
  (q : K → Module.End ℂ (ι → ℂ)) (he : ∀ k z p, eval z (r.op k p) = eval (q k z) p)

include C he

theorem source_motion [Algebra (Poly W) (Pol ι)]
    (hβ : algebraMap (Poly W) (Pol ι) = pullback β α)
    (s : K → V ≃ₗ[ℂ] V) (hs : ∀ k, s k ∈ Q.isometryGroup)
    (ho : ∀ g ∈ Q.compactGroup, ∃ k, s k = g)
    (hq : ∀ k z, β (q k z) = howeAction (1,s k) (β z)) :
    (∀ k (u : Coordinate W), r.op k (creation u) = creation u) ∧ r.Rotates W := by
  constructor
  · intro k u
    apply MvPolynomial.funext
    intro z
    rw [he, C.eval_creation hβ, C.eval_creation hβ, hq,
      P.momentLeft_howeAction Q P.isometryGroup.one_mem (hs k)]
    rfl
  intro z hz d hd
  obtain ⟨g, hg, c, hc, hv⟩ := C.rotates hβ z hz d hd
  obtain ⟨k, rfl⟩ := ho g hg
  exact ⟨k, c, hc, fun p ↦ by rw [he, C.injective ((hq k z).trans hv.symm)]⟩

theorem target_motion [Algebra (Poly V) (Pol ι)]
    (hα : algebraMap (Poly V) (Pol ι) = pullback α β)
    (s : K → W ≃ₗ[ℂ] W) (hs : ∀ k, s k ∈ P.isometryGroup)
    (ho : ∀ g ∈ P.compactGroup, ∃ k, s k = g)
    (hq : ∀ k z, β (q k z) = howeAction (s k,1) (β z)) :
    (∀ k (u : Coordinate V), r.op k (creation u) = creation u) ∧ r.Rotates V := by
  constructor
  · intro k u
    apply MvPolynomial.funext
    intro z
    rw [he, C.eval_source hα, C.eval_source hα, hq,
      P.momentRight_howeAction Q (hs k) Q.isometryGroup.one_mem]
    rfl
  intro z hz d hd
  obtain ⟨g, hg, c, hc, hv⟩ := C.rotates_target hα z hz d hd
  obtain ⟨k, rfl⟩ := ho g hg
  exact ⟨k, c, hc, fun p ↦ by rw [he, C.injective ((hq k z).trans hv.symm)]⟩

end BMSZ.Analysis.SectionTen.Moment.Fock.Chart
