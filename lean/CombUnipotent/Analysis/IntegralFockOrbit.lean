import CombUnipotent.Analysis.IntegralFockGraded
import CombUnipotent.Analysis.StarGenerationAlgebraic

/-! # Compact finite vectors in a dense algebraic image -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module MeasureTheory QuotientDual StarExact
open scoped Classical

variable {K G X : Type*} [Group K] [Group G]
  [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [PolynormableSpace ℂ X] [T2Space X]
  {i : K →* G} {t : G →* (X →L[ℂ] X)}
  {V I : Type*} [AddCommGroup V] [Module ℂ V] [Fintype I]
  {P : Paths V G I} {F : Layers V X}

theorem dense_alg (hF : Layers.Good P i t F)
    (hc : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ}) : Dense (alg F : Set X) := by
  exact (Decay.finite_dense hc ha).mono (fun x hx ↦ mem_alg.mpr (hF.exhaustive x hx))

variable [FirstCountableTopology X] [BaireSpace X] [dk.IsInvInvariant]

omit [T2Space K] in
/-- The dense image has no topology of its own. Stability and local
finiteness suffice to identify it with the entire compact finite part. -/
theorem finite_mem_of_dense (hc : ∀ x, Continuous fun k ↦ t (i k) x)
    (ha : Admissible dk i t) {R : Submodule ℂ X} (hd : Dense (R : Set X))
    (hs : ∀ k x, x ∈ R → t (i k) x ∈ R) (hf : ∀ x ∈ R, FiniteOrbit i t x)
    {y : X} (hy : FiniteOrbit i t y) : y ∈ R := by
  have := separating (X := X)
  obtain ⟨κ,hκ,hκ',hr⟩ := reproduced_inverse (finite_reproduced dk i t y (hc _) hy)
  obtain ⟨S,hS,hv⟩ := ha κ hκ hκ'
  have hs' : ∀ U : Submodule ℂ X, FiniteDimensional ℂ U →
      ∀ z : X, (∀ L : X →L[ℂ] ℂ, (∀ x ∈ U, L x = 0) → L z = 0) → z ∈ U := by
    intro U hU z hz
    have := separating_quotient U.isClosed_of_finiteDimensional
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    rw [map_zero]
    exact hz (L.comp U.mkQL) fun x hx ↦
      (congrArg L ((Submodule.Quotient.mk_eq_zero _).mpr hx)).trans (map_zero L)
  have hfin : FiniteDimensional ℂ (R ⊓ S : Submodule ℂ X) :=
    Submodule.finiteDimensional_of_le (S₂ := S) inf_le_right
  refine (inf_le_left : R ⊓ S ≤ R) (hs' _ hfin y ?_)
  intro L hL
  obtain ⟨T,_,hT⟩ := Decay.finite_functional (dk := dk) hc L (hκ.comp continuous_inv)
    (inverse_kernel hκ')
  have he (x : X) : T x = ∫ k, κ k * L (t (i k)⁻¹ x) ∂dk := by
    rw [hT]
    simpa only [Function.comp_apply,map_inv,inv_inv] using
      (integral_inv_eq_self (fun k ↦ κ k * L (t (i k)⁻¹ x)) dk)
  rw [hr,← he]
  apply closure_minimal _ (isClosed_eq T.continuous continuous_const) (hd y)
  intro x hx
  obtain ⟨z,hz,hz'⟩ := hv x
  change T x = 0
  rw [he,← hz']
  apply hL
  let U := Submodule.span ℂ (Set.range fun k ↦ t (i k) x)
  have hu : U ≤ R := Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact hs _ _ hx)
  refine ⟨hu (hs' U (hf _ hx) z ?_),hz⟩
  intro A hA
  have h₀ (k : K) : A (t (i k)⁻¹ x) = 0 := by
    rw [← map_inv]
    exact hA _ (Submodule.subset_span (Set.mem_range_self k⁻¹))
  rw [hz']
  simp only [h₀,mul_zero,integral_zero]

end BMSZ.Analysis.SectionTen.Moment.Fock
