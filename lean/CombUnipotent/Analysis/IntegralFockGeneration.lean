import CombUnipotent.Analysis.IntegralFockCovariant

/-! # Lemma 8.3 from null-fibre rotations and compact polynomial action -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open MeasureTheory Module TensorProduct
open scoped Classical TensorProduct

variable {ι V W M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  [IsScalarTower ℂ (Poly V) (Pol ι)] [IsScalarTower ℂ (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]
  [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {K G : Type*} [Group K] [TopologicalSpace K] {a : G → Pol ι → Pol ι} {u : G → M →+ M}

namespace PolynomialMotion

def Rotates (r : PolynomialMotion K ι) (W : Type*) [AddCommGroup W] [Module ℂ W]
    [Algebra (Poly W) (Pol ι)] : Prop :=
  ∀ z : ι → ℂ, (∀ u : Coordinate W, MvPolynomial.eval z (creation u) = 0) →
    ∀ d : ℕ, 0 < d → ∃ k : K, ∃ c : ℂ, c^d ≠ 1 ∧
      ∀ p, MvPolynomial.eval z (r.op k p) = MvPolynomial.eval (c • z) p

end PolynomialMotion

namespace Covariant
variable (D : Covariant K V a u)
  [CompactSpace K] [IsTopologicalGroup K] [Finite ι] [Module.Finite (Poly V) M]

/-- Finite-dimensionality of smooth spaces, a first fundamental theorem
and joint harmonic decomposition are unnecessary for this implication. -/
theorem lemma_8_3 (h : MomentAction W ι)
    (hfix : ∀ k (u : Coordinate W), D.ring.op k (creation u) = creation u)
    (hn : D.ring.Rotates W) :
    Module.Finite (Poly W) (Theta (Poly V) (Poly W) a u) := by
  let := borel K
  have : BorelSpace K := ⟨rfl⟩
  let dk : Measure K := Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  have : IsProbabilityMeasure dk := ⟨Measure.haarMeasure_self⟩
  have hnull : Null (D.ring.reynolds dk) W := by
    intro z hz d hd
    obtain ⟨k,c,hc,he⟩ := hn z hz d hd
    exact ⟨c,hc,fun p hp ↦ by rw [← he,(D.ring.fixed dk p).mp hp k]⟩
  obtain ⟨s,hs⟩ := (D.ring.reynolds dk).finite hnull h
    (fun v ↦ (D.ring.fixed dk _).mpr (fun k ↦ hfix k v))
  obtain ⟨S,hS,ht⟩ := D.ring.finite_span dk D.tensor D.semi_tensor hs
  let L := (diagonal (Poly V) (Poly W) a u).mkQ
  have : Module.Finite (Poly W) S := Module.Finite.of_fg hS
  apply Module.Finite.of_surjective (L.comp S.subtype)
  intro y
  obtain ⟨z,rfl⟩ := (diagonal (Poly V) (Poly W) a u).mkQ_surjective y
  refine ⟨⟨mean dk D.tensor.finite z,ht z⟩,?_⟩
  let Q := (diagonal (Poly V) (Poly W) a u).restrictScalars ℂ
  exact D.tensor.factor dk Q.mkQ (D.modulo W) z

end Covariant
end BMSZ.Analysis.SectionTen.Moment.Fock
