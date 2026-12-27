import CombUnipotent.Analysis.SphericalUpperInterpolation

/-!
# The upper Harish-Chandra estimate using reduced-word coordinates

The only additional group data are coordinates of the conull open cell, a
regular root string with its rank-one coordinate identities, and the support
of the terminal compact measure and the nilradical principal minor.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.Bruhat
open Real MeasureTheory RootDensity

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B]
  {D : ANCoordinates B K}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {R : Signature} {a : Coord R.rank → G}
  {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
  {A : Adjoint B K R a ι m}
  [MeasurableSpace G] [MeasurableSpace B] {dg : Measure G} {db : Measure B}

/-- A reduced root chain in open-cell Haar coordinates. The support set
is the product of the opposite nilpotent group and the compact centralizer. -/
structure Cell (D : ANCoordinates B K) (A : Adjoint B K R a ι m)
    (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (dg : Measure G) (db : Measure B) where
  positive : A.PositiveRoots
  seed : Seed D E
  roots : List (Root seed)
  reduced : regular seed.r roots
  terminal : Measure G
  probability : IsProbabilityMeasure terminal
  compact : ∀ᵐ x ∂terminal, x ∈ K
  haar : OpenHaar dg db (chain terminal roots)
  cell : Set G
  support : ∀ᵐ x ∂chain terminal roots, x ∈ cell
  stable : ∀ t, ∀ x ∈ cell, a t * x * (a t)⁻¹ ∈ cell
  minor : ∀ x ∈ cell, A.flag x

namespace Cell
variable [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace B] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [db.IsHaarMeasure]
  (Z : Cell D A E dg db) (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]

theorem upper : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ R.chamber,
    D.sphericalFunction dk (a t) ≤
      C * poly Z.roots.length t * exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) := by
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  have := Z.probability
  let μ := chain Z.terminal Z.roots
  have : SFinite μ := sfinite Z.terminal Z.roots
  obtain ⟨C, hc, hC⟩ := D.compact_mean dg db dk μ Z.haar
  obtain ⟨M, hm, hM⟩ := mellin Z.terminal Z.compact Z.roots Z.reduced
  have hs := zero_lt_one.trans_le (one_le_slope R)
  refine ⟨C * exp 1 * M * slope R ^ Z.roots.length, by positivity, ?_⟩
  intro t ht
  let r := rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t
  let f (k : K) := D.weight ((k : G)*(a t)⁻¹)
  have hf : Continuous f :=
    ((D.picture dg db dk).cont_j.comp (continuous_subtypeVal.mul continuous_const))
  have h₀ : D.sphericalFunction dk (a t) =
      C * ∫ x, D.weight x ^ 2 * f (D.κ x) ∂μ := by
    rw [← (D.formula dg db dk).inv]
    exact hC f hf
  obtain ⟨hi, he⟩ := hM (perturb R t) (perturb_pos R t) (perturb_le R t)
  have h₁ : (∫ x, D.weight x ^ 2 * f (D.κ x) ∂μ) ≤
      exp 1 * exp (-r) * (∫ x, Z.seed.sectionValue Z.seed.r (perturb R t) x ∂μ) := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
    · exact ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (D.weight_pos _).le
    · filter_upwards [Z.support] with x hx
      exact cell_bound Z.positive Z.seed ht x (Z.minor _ (Z.stable t x hx))
  rw [h₀]
  refine (mul_le_mul_of_nonneg_left (h₁.trans
    (mul_le_mul_of_nonneg_left he (by positivity))) hc.le).trans_eq ?_
  unfold r perturb poly
  rw [inv_pow, div_inv_eq_mul, mul_pow]
  ring

/-- Both Harish-Chandra estimates as a record, with the radial continuation
outside any specified subchamber. -/
def hc {T : Set (Coord R.rank)} (hT : T ⊆ R.chamber) :
    HC R.kind.alpha R.kind.beta (R.kind.nu R.dim) (D.profile (R := R) dk a T) :=
  Adjoint.hc D dk A hT (Z.upper dk).choose Z.roots.length
    (fun t ht ↦ (Z.upper dk).choose_spec.2 t (hT ht))

end Cell
end BMSZ.Analysis.Positive.Bruhat
