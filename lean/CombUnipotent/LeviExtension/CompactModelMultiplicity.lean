import CombUnipotent.LeviExtension.CompactModelAdmissible
import CombUnipotent.LeviExtension.CompactModelEvaluation
import CombUnipotent.Theory.ActionPullback

/-! # Finite multiplicities from the smaller compact group -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
  {S : Sections D X Y}

open WavefrontRow.Incidence.Germs.Column FineExterior

/-- The usual profile formulation of admissibility already follows
on a separating family of compact sections. An extra scalar on the
smaller compact subgroup is allowed. -/
theorem compact_admissible [SeparatingDual ℂ X.V]
    {L : Subgroup H} (hx : Admissible L X)
    (h : TrivialOverlap D)
    (hi : ∀ l : L, ∃ (p : Q) (k : K) (c : ℂ), (p : G) = k ∧
      ∀ x, X.act l x = c • X.act (S.levi p) x) :
    Admissible K Y := by
  choose p i χ he ha using hi
  apply admissible_of_compact_evaluation hx (fun k ↦ value S k)
    (fun k y ↦ compact_eval_translate S y k) S.separates i χ
  intro l k y
  change X.act l (S.realize y k) = χ l • S.realize y ((i l*k : K) : G)
  rw [ha l]
  exact congrArg (χ l • ·) (compact_covariant (S := S) h y (p l) (i l) (he l) k).symm

/-- On a finite test module it is enough to check the restricted
test on the smaller compact group. -/
theorem compact_finite_hom (h : TrivialOverlap D) (T : Action K)
    {L : Type} [Group L] (i : L →* K) (j : L →* H) (p : L → Q)
    (hp : ∀ a, (p a : G) = i a) (he : ∀ a, X.act (S.levi (p a)) = X.act (j a))
    (hf : FiniteDimensional ℂ (Hom j (Langlands.pull i T) X)) :
    FiniteDimensional ℂ (Hom K.subtype T Y) :=
  compact_multiplicity S h T
    (compactWeights_finite T i j p hp he (Langlands.pull i T)
      (ContinuousLinearEquiv.refl ℂ T.V) (fun _ _ ↦ rfl) hf)

end BMSZ.Theory.LeviExtension
