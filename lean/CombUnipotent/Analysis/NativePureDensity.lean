import CombUnipotent.Analysis.NativePure
import CombUnipotent.Analysis.IntegralFockOrbit
import CombUnipotent.Analysis.QuotientDualDescent

/-! # The compact finite vectors of a full lift from a dense set of tensors -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Analytic

open MeasureTheory QuotientDual StarExact.Decay Symplectic Heisenberg Module

variable {G H E K ι : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {l : ℕ} (Ω : Heisenberg.Oscillator (G × H) l) (π : H →* (E →L[ℂ] E))
  {φ : Pol ι →ₗ[ℂ] Model l} (hφ : DenseRange φ) {T : Set E} (hT : Dense T)

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient

include hφ hT in
theorem dense_subspace [PolynormableSpace ℂ E] (S : Submodule ℂ (Lift Ω π))
    (hs : ∀ p x, x ∈ T → Analytic.pure Ω π (φ p) x ∈ S) : Dense (S : Set (Lift Ω π)) := by
  have hm : ∀ v x, Analytic.pure Ω π v x ∈ S.topologicalClosure :=
    dense_pure (Analytic.pure Ω π · ·) _ _ φ (continuous_pure Ω π)
      S.isClosed_topologicalClosure hφ hT
      (fun p x hx ↦ S.le_topologicalClosure (hs p x hx))
  intro y
  let N := Positive.Target.rel π (Symplectic.source Ω)
  obtain ⟨z, rfl⟩ := N.mkQ_surjective y
  change N.mkQ z ∈ S.topologicalClosure
  apply CompletedTensor.induct z (S.isClosed_topologicalClosure.preimage N.continuous_mkQ)
    (fun x v ↦ hm v x)
  intro a b ha hb
  rw [map_add]
  exact S.topologicalClosure.add_mem ha hb

variable [Group K] {i : K →* G}

theorem finite_pure {p : Model l} (hp : FiniteOrbit i (Symplectic.target Ω).act p) (x : E) :
    FiniteOrbit i (full Ω π) (Analytic.pure Ω π p x) :=
  hp.map (fixVector Ω π x) (fun g v ↦ target_eq Ω π g v x)

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsInvInvariant] [dk.IsOpenPosMeasure]
  [PolynormableSpace ℂ E] [T2Space (Lift Ω π)] [FirstCountableTopology (Lift Ω π)]
  [BaireSpace (Lift Ω π)]

include hφ hT in
theorem finite_in_subspace (hc : ∀ y, Continuous fun k ↦ full Ω π (i k) y)
    (ha : Admissible dk i (full Ω π))
    (hf : ∀ p, FiniteOrbit i (Symplectic.target Ω).act (φ p))
    (hm : ∀ p k, ∃ q, (Symplectic.target Ω).act (i k) (φ p) = φ q)
    (S : Submodule ℂ (Lift Ω π)) (hs : ∀ p x, x ∈ T → Analytic.pure Ω π (φ p) x ∈ S) :
    finiteSpace i (full Ω π) ≤ S := by
  let U := Submodule.span ℂ {z | ∃ p x, x ∈ T ∧ Analytic.pure Ω π (φ p) x = z}
  have hu (p) (x) (hx : x ∈ T) : Analytic.pure Ω π (φ p) x ∈ U :=
    Submodule.subset_span ⟨p, x, hx, rfl⟩
  have hd := dense_subspace Ω π hφ hT U hu
  have hU : U ≤ S := Submodule.span_le.mpr (by rintro _ ⟨p, x, hx, rfl⟩; exact hs p x hx)
  have hv : U ≤ finiteSpace i (full Ω π) :=
    Submodule.span_le.mpr (by rintro _ ⟨p, x, _, rfl⟩; exact finite_pure Ω π (hf p) x)
  have hh (k : K) : U ≤ U.comap (full Ω π (i k)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, x, hx, rfl⟩
    obtain ⟨q, hq⟩ := hm p k
    change full Ω π (i k) (Analytic.pure Ω π (φ p) x) ∈ U
    rw [← target_eq, hq]
    exact hu q x hx
  intro y hy
  exact hU (finite_mem_of_dense hc ha hd (fun k _ hx ↦ hh k hx) (fun _ hx ↦ hv hx) hy)

end BMSZ.Analysis.SectionTen.Moment.Fock.Analytic
