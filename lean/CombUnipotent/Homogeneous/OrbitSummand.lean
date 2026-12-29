import CombUnipotent.Homogeneous.TransferClasses

/-! # The full joint-fibre condition expressed with target bundles -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

variable [FiniteDimensional ℂ V]

variable {W H : Type} [AddCommGroup W] [Module ℂ W] [Group H] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {t : Cover H P} {ys : DualPart}
open scoped TensorProduct

variable (ht : AC.ClassicalCover t)

/-- The quotient in (4.18) for one joint point, with the corrected
actions on a source and a target stabilizer fibre. -/
def JointQuotient (A : AC.Generator s ys) (j : (orbitRanks P xs).points)
    (f : W →ₗ[ℂ] V) (D : AC.Generator (dualCover t) xs) : Prop :=
  ∃ h : D.base = j, ∃ q : A.space →ₗ[ℂ] D.space,
    Function.Surjective q ∧ q.ker = AC.relations A f ∧
      ∀ (k : Stabilizer.groupAt (dualCover t) (orbitRanks P xs) j)
        (g : Stabilizer.groupAt s (orbitRanks C ys) A.base), s.Matches t f g.val k.val →
          ∀ x, D.atBase h k (q x) = (t.vacuum k.val * s.vacuum g.val) • q (A.action g x)

/-- The same class is required for every joint point, and an empty
incident set contributes zero. -/
def OrbitSummand (A : AC.Generator s ys) (j : (orbitRanks P xs).points)
    (v : (orbitBundles (dualCover t) xs).K) : Prop :=
  let Z := AC.incident P C A.base j
  (¬ Z.Nonempty → v = 0) ∧
  ∀ f ∈ Z, ∃ E : onOrbit (dualCover t) xs, v = (orbitBundles (dualCover t) xs).bundle E ∧
    JointQuotient A j f (E.fibre (classical_family _ (dual_classical ht)))

theorem summand_iff (A : AC.Generator s ys) (j : (orbitRanks P xs).points)
    (v : (orbitBundles (dualCover t) xs).K) :
    OrbitSummand ht A j v ↔ AC.Summand A t j (classicalOrder (dual_classical ht) xs v) := by
  let h := dual_classical ht
  constructor
  · rintro ⟨hz,he⟩
    refine ⟨fun hZ ↦ by rw [hz hZ,map_zero],fun f hf ↦ ?_⟩
    obtain ⟨E,rfl,hE⟩ := he f hf
    obtain ⟨hj,q,hq⟩ := hE
    exact ⟨_,hj,classicalOrder_bundle h E,q,hq⟩
  rintro ⟨hz,he⟩
  refine ⟨fun hZ ↦ (classicalOrder h xs).injective ((hz hZ).trans (map_zero _).symm),
    fun f hf ↦ ?_⟩
  obtain ⟨D,hj,hd,q,hq⟩ := he f hf
  refine ⟨associatedBundle (classical_family _ h) D,?_,?_⟩
  · exact (classicalOrder h xs).injective (hd.trans
      (((classicalOrder h xs).apply_symm_apply _).symm.trans
        (congrArg (classicalOrder h xs) (classicalOrder_inverse h D))))
  · rw [associated_fibre]
    exact ⟨hj,q,hq⟩

end BMSZ.Homogeneous
