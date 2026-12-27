import CombUnipotent.Analysis.SphericalLower

/-!
# Radial Harish-Chandra data using only the remaining upper estimate

The admissible chamber may be an arbitrary subset of the closed chamber.
Outside it we use the exponential profile from the definition of HC.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open RootDensity Real MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B]
  {R : Signature} (D : ANCoordinates B K)
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsProbabilityMeasure dk]
  (a : Coord R.rank → G) (S : Set (Coord R.rank))

def ANCoordinates.profile (t : Coord R.rank) : ℝ := by
  classical
  exact if t ∈ S then D.sphericalFunction dk (a t)
    else exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t)

omit [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure dk] in
theorem ANCoordinates.profile_mem {t : Coord R.rank} (ht : t ∈ S) :
    D.profile (R := R) dk a S t = D.sphericalFunction dk (a t) := by
  simp only [profile, ite_eq_left ht]

variable {a S} {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
  (A : Adjoint B K R a ι m)

include A in
theorem Adjoint.profile_lower (hs : S ⊆ R.chamber) (t : Coord R.rank) :
    exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) ≤
      D.profile (R := R) dk a S t := by
  unfold ANCoordinates.profile
  split
  · exact A.lower D dk (hs ‹_›)
  · exact le_rfl

/-- The single remaining estimate needed for the global HC record. -/
def Adjoint.hc (A : Adjoint B K R a ι m) (hs : S ⊆ R.chamber) (C : ℝ) (k : ℕ)
    (hu : ∀ t ∈ S, D.sphericalFunction dk (a t) ≤
      C * poly k t * exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t)) :
    HC R.kind.alpha R.kind.beta (R.kind.nu R.dim) (D.profile (R := R) dk a S) where
  pos t := (exp_pos _).trans_le (A.profile_lower D dk hs t)
  C := max C 1
  hC := zero_lt_one.trans_le (le_max_right _ _)
  k := k
  upper t := by
    by_cases ht : t ∈ S
    · rw [D.profile_mem (R := R) _ _ _ ht]
      exact (hu t ht).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (poly_nonneg k t)) (exp_pos _).le
    · simp only [ANCoordinates.profile, ite_eq_right ht]
      exact le_mul_of_one_le_left (exp_pos _).le (one_le_mul_of_one_le_of_one_le
        (le_max_right _ _) (one_le_pow₀ (le_add_of_nonneg_right (mass_nonneg t))))
  lower t := by
    have h := A.profile_lower D dk hs t
    exact h.trans (le_mul_of_one_le_left ((exp_pos _).le.trans h) (le_max_right _ _))

omit [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure dk] in
/-- Radial coordinates recover the group function by bi-invariance. -/
theorem ANCoordinates.profile_coord
    (X : XiFormula dk (D.sphericalFunction dk)) (T : G → Coord R.rank)
    (h : ∀ g, T g ∈ S ∧ ∃ k l : K, g = (k : G) * a (T g) * (l : G)) (g : G) :
    D.profile (R := R) dk a S (T g) = D.sphericalFunction dk g := by
  obtain ⟨ht, k, l, he⟩ := h g
  rw [D.profile_mem (R := R) _ _ _ ht]
  conv_rhs => rw [he, mul_assoc, X.left, ← X.inv, mul_inv_rev, ← Subgroup.coe_inv, X.left, X.inv]

end BMSZ.Analysis.Positive
