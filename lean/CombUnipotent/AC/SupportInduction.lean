import CombUnipotent.AC.SimpleSupport
import CombUnipotent.AC.HCAnnihilator
import CombUnipotent.AC.HCComposition
import CombUnipotent.AC.SupportSequence

/-! # From a witness in every simple quotient to a two-sided annihilator bound -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}

variable [FiniteDimensional ℂ V] {xs : DualPart}

theorem bounded_zero [Subsingleton X] (M : HC s X) (xs : DualPart) : M.bounded xs := by
  have he : (1 : UniversalEnvelopingAlgebra ℂ (matrixLie Q)) ∈ M.fibre.ann :=
    mem.mpr fun _ ↦ Subsingleton.elim (α := X) _ _
  unfold bounded AV.PBW.av
  rw [AV.PBW.variety_unit _ he]
  exact Set.empty_subset _

/-- The induction uses the pullback and image filtrations only.
There is no application of boundedness to an unknown constituent. -/
theorem bounded_of_power (h : DenseWitness s) (hs : ClassicalCover s)
    (hx : (shape Q xs).Nonempty) (hl : M.FiniteLength) :
    ∀ (F : Layers V X), Good F M.K → (∀ u, F.act u = M.D (direction Q u)) →
      ∀ n, power F.Gr (sliceIdeal Q xs) n = ⊥ → M.bounded xs := by
  let P := fun (T : Type) [AddCommGroup T] [Module ℂ T] (A : HC s T) ↦
    ∀ (F : Layers V T), Good F A.K → (∀ u, F.act u = A.D (direction Q u)) →
      ∀ n, power F.Gr (sliceIdeal Q xs) n = ⊥ → A.bounded xs
  refine hl.induction P ?_ ?_
  · intro T _ _ A ht _ _ _ _ _
    exact bounded_zero A xs
  intro T _ _ A U hi ih F hF ha n hn
  let e := canonical U.prop
  obtain ⟨hp,hq⟩ := e.powers ha (sliceIdeal Q xs) hn
  exact e.bounded_iff.mpr ⟨ih _ (e.good_pull hF ha) (fun _ ↦ rfl) n hp,
    simple_bound h hs hx hi (e.good_push hF ha) (fun _ ↦ rfl) hq⟩

theorem comparison_of_witness (h : DenseWitness s) (xs : DualPart) :
    VoganComparison s xs := by
  intro hs hx X _ _ M hl F hF ha
  exact ⟨power_of_bounded hF ha,fun ⟨n,hn⟩ ↦ bounded_of_power h hs hx hl F hF ha n hn⟩

/-- The only external input is the irreducible statement of issue 151.
The forward implication is proved without any input in PBWPower. -/
theorem vogan_comparison [LocalAssumptions.DenseOrbit s] (xs : DualPart) :
    VoganComparison s xs :=
  comparison_of_witness LocalAssumptions.DenseOrbit.witness xs

end BMSZ.AC.HC
