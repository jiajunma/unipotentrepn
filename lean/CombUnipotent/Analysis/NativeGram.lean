import CombUnipotent.Analysis.SphericalRootsBK
import CombUnipotent.Analysis.SphericalRootsData
import CombUnipotent.Analysis.SphericalRootsOppositeModular
import CombUnipotent.Analysis.SphericalRootsUnimodular
import CombUnipotent.Analysis.SphericalVectorPositive

/-!
# JAMS 6.16 for general Cartan and Iwasawa decompositions

Use the algebraic decompositions of a real reductive group, with B = AN.
The proof allows any ambient group with these decompositions. In particular
we do not require a matrix realization, connectedness or a split centre.
-/

noncomputable section
namespace BMSZ.Analysis.Positive

open MeasureTheory MeasureTheory.Measure Topology
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The two decompositions, with no topology on the inverse factorization
and no density, integration formula or measure invariance as input.
The Cartan condition only uses θ on the noncompact factor. -/
structure CartanIwasawa (B K : Subgroup G) where
  θ : G ≃ₜ* G
  cartan : ∀ g : G, ∃ (k : K) (p : G), g = (k : G) * p ∧ θ p = p⁻¹
  closed : IsClosed (B : Set G)
  iwasawa : Function.Bijective fun z : K × B ↦ (z.2 : G) * (z.1 : G)⁻¹

namespace CartanIwasawa

open Triangular.Chart

variable [T2Space G] [SecondCountableTopology G] {B K : Subgroup G} [CompactSpace K]
  (D : CartanIwasawa B K)

/-- Compactness of K makes the continuous product proper. -/
def coordinates : ANCoordinates B K := by
  have hp : IsProperMap (product B K) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨product_cont, fun U hu ↦ ?_⟩
    have hk : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
    have hb := D.closed.isClosedEmbedding_subtypeVal.isCompact_preimage (hu.mul hk)
    refine IsCompact.of_isClosed_subset (isCompact_univ.prod hb)
      (hu.isClosed.preimage product_cont) ?_
    rintro ⟨k,b⟩ h
    exact ⟨Set.mem_univ _, Set.mem_mul.mpr ⟨_, h, k, k.property, inv_mul_cancel_right _ _⟩⟩
  exact ⟨(Equiv.ofBijective (product B K) D.iwasawa).toHomeomorphOfContinuousClosed
    product_cont hp.isClosedMap, fun _ _ ↦ rfl⟩

variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (dg : Measure G) [dg.IsHaarMeasure]

/-- Harish-Chandra's Ξ, with the probability Haar measure on K. -/
def spherical (g : G) : ℝ :=
  letI := D.closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  D.coordinates.sphericalFunction (ClassicalRoots.probability K) g

omit [SecondCountableTopology G] [T2Space G] in
include dg in
theorem compact_character (k : K) : modularCharacter (k : G) = 1 := by
  let f (x : K) := (modularCharacter (x : G) : ℝ)
  have hc : Continuous f := (ANCoordinates.modular_continuous dg).comp continuous_subtypeVal
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have h (u : K) : f u ≤ 1 := by
    have hu : f (m*u) ≤ f m := hm (Set.mem_univ _)
    have he : f (m*u) = f m * f u := by simp only [f, Subgroup.coe_mul, map_mul, NNReal.coe_mul]
    have hp : 0 < f m := modularCharacterFun_pos _
    rw [he] at hu
    exact le_of_mul_le_mul_left (by simpa using hu) hp
  have he : f k * f k⁻¹ = 1 := by
    simp only [f, ← NNReal.coe_mul, ← map_mul, ← Subgroup.coe_mul, mul_inv_cancel,
      Subgroup.coe_one, map_one, NNReal.coe_one]
  exact NNReal.coe_injective (show f k = 1 from
    le_antisymm (h k) (he ▸ mul_le_of_le_one_right (by unfold f; positivity) (h k⁻¹)))

include D in
theorem inversion : dg.IsInvInvariant := by
  have hm (g : G) : modularCharacter g = 1 := by
    obtain ⟨k, p, rfl, hθ⟩ := D.cartan g
    rw [map_mul, compact_character dg k, one_mul]
    have h := ClassicalRoots.modular_auto dg D.θ p
    rw [hθ] at h
    have he : modularCharacter p * modularCharacter p = 1 := by
      conv_lhs => rhs; rw [← h]
      rw [← map_mul, mul_inv_cancel, map_one]
    exact (sq_eq_sq₀ (show 0 ≤ modularCharacter p from bot_le) zero_le_one).mp
      (by rw [sq, he, one_pow])
  have : dg.IsMulRightInvariant := by
    constructor
    intro g
    rw [isMulLeftInvariant_eq_smul (dg.map (· * g)) dg,
      ← modularCharacterFun_eq_haarScalarFactor dg]
    change modularCharacter g • dg = dg
    rw [hm, one_smul]
  exact ClassicalRoots.inversion dg

variable {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-- Lemma 6.16 for arbitrary finite systems of vectors and every Haar
normalization. Only the second family is required to be K-finite. -/
theorem lemma_6_16 {π : Action G P} {τ : Action G Q}
    (hπ : ∀ z, Continuous fun g ↦ π g z) (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (hw : WeakRegular dg τ) {r : ℕ} (u : Fin r → P) (v : Fin r → Q)
    (hk : ∀ i, KFinite K τ (v i))
    (hi : ∀ i j, Integrable (fun g ↦ coeff π (u i) (u j) g * (D.spherical g : ℂ)) dg) :
    Integrable (gram π τ u v) dg ∧ Nonnegative (∫ g, gram π τ u v g ∂dg) := by
  have := D.inversion dg
  have := D.closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  exact D.coordinates.hls dg (Measure.haar (G := B)) (ClassicalRoots.probability K)
    hπ hτ hw r u v hk hi

end CartanIwasawa
end BMSZ.Analysis.Positive
