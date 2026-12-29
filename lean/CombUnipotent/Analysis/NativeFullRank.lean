import CombUnipotent.Analysis.NativeDenseRank
import CombUnipotent.Analysis.NativePureDensity
import CombUnipotent.Analysis.NativePairSpan

/-! # Admissibility of the full lift from the target compact kernels -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Analytic

open MeasureTheory QuotientDual StarExact Symplectic Heisenberg Module

variable {G H E K ι V : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {l : ℕ} (Ω : Heisenberg.Oscillator (G × H) l) (π : H →* (E →L[ℂ] E))
  [AddCommGroup V] [Module ℂ V] {φ : Pol ι →ₗ[ℂ] Model l}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsInvInvariant] {i : K →* G}
  [PolynormableSpace ℂ E] [T2Space (Lift Ω π)] [FirstCountableTopology (Lift Ω π)]
  [BaireSpace (Lift Ω π)]

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient

/-- The source trace action is moved to the representation factor.
Consequently finitely many oscillator vectors suffice for each kernel. -/
theorem full_rank (hc : ∀ y, Continuous fun k ↦ full Ω π (i k) y)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) (full Ω π) {κ | Continuous κ})
    (hφ : DenseRange φ)
    {D : Coordinate V → Module.End ℂ (Pol ι)} (B : Coordinate V → Module.End ℂ E)
    (ht : CompactTypes dk φ ((Symplectic.target Ω).act.comp i) D)
    (hd : ∀ u p x, Analytic.pure Ω π (φ (D u p)) x + Analytic.pure Ω π (φ p) (B u x) = 0)
    (hf : ∀ p, FiniteDimensional ℂ (LinearMap.range (Analytic.pure Ω π (φ p)))) :
    Admissible dk i (full Ω π) := by
  refine admissible_of_total hc ha (fun z : Pol ι × E ↦ Analytic.pure Ω π (φ z.1) z.2)
    (fun S hs ↦ dense_subspace Ω π hφ dense_univ S (fun p x _ ↦ hs (p, x))) ?_
  intro κ hκ hk
  obtain ⟨U, hU, hu⟩ := ht κ hκ hk
  obtain ⟨S, hS, hs⟩ := hU.finite_pairs (polynomial Ω π φ) B hd hf
  refine ⟨S, hS, ?_⟩
  rintro ⟨p, x⟩
  obtain ⟨q, hq, he⟩ := hu p
  refine ⟨_, hs q hq x, fun L ↦ ?_⟩
  change (L.comp (fixVector Ω π x)) (φ q) = _
  rw [he]
  apply integral_congr_ae
  filter_upwards with k
  change κ k * L (Analytic.pure Ω π ((Symplectic.target Ω).act (i k⁻¹) (φ p)) x) =
    κ k * L (full Ω π (i k)⁻¹ (Analytic.pure Ω π (φ p) x))
  rw [target_eq, map_inv i]

end BMSZ.Analysis.SectionTen.Moment.Fock.Analytic
