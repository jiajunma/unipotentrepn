import CombUnipotent.Homogeneous.SummandLine
import CombUnipotent.Homogeneous.ClassicalAdmissible

/-! # Lemma 8.23 on admissible bundles over a single classical nilpotent orbit -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}

variable (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hv : Stabilizer.VacuumSquares s t C.gradingSignature P.gradingSignature)
  {p x : Module.End ℂ W} {y : Module.End ℂ V} {k : ℂ → H}

variable (ht : AC.ClassicalCover t) (hb : Realizes P b)
  {A : AC.Generator s (DualPart.momentDescent xs (finrank ℂ V))}
  {B : AC.Generator (dualCover t) xs}

variable (hs : AC.ClassicalCover s) {b' : Analysis.Kind} (hs' : Realizes C b')
  {E : onOrbit s (DualPart.momentDescent xs (finrank ℂ V))}
  {w : (orbitBundles (dualCover t) xs).K}

include hd hr hv ht hb hs hs'

theorem orbit_summand_line (he : AdmissibleBundle E)
    (h : OrbitSummand ht (E.fibre (classical_family _ hs)) j w) :
    w = 0 ∨ ∃ d : Cycle.Datum (dualCover t) ((orbitRanks P xs).matrix j),
      w = (orbitBundles (dualCover t) xs).bundle (orbitLine (dual_classical ht) d) := by
  obtain ⟨e,he'⟩ := admissible_fibre_line hs hs' E
    (((orbitRanks_placed C _).index s).slice E.base) he
  rw [he',orbitLine_fibre,summand_iff] at h
  rcases summand_admissible hd hr hv ht hb e h with hz|⟨d,hd⟩
  · exact Or.inl ((map_eq_zero_iff _ (classicalOrder (dual_classical ht) xs).injective).mp hz)
  exact Or.inr ⟨d,(classicalOrder (dual_classical ht) xs).injective
    (hd.trans (orbitLine_class (dual_classical ht) d).symm)⟩

theorem lemma_8_23 (he : AdmissibleBundle E)
    (h : OrbitSummand ht (E.fibre (classical_family _ hs)) j w) :
    (1 : ℂ) ⊗ₜ[ℤ] w = 0 ∨ ∃ F : onOrbit (dualCover t) xs,
      F.base = j ∧ AdmissibleBundle F ∧
      (1 : ℂ) ⊗ₜ[ℤ] w = pureBundle (orbitBundles (dualCover t) xs) F := by
  rcases orbit_summand_line hd hr hv ht hb hs hs' he h with rfl|⟨d,rfl⟩
  · exact Or.inl (TensorProduct.tmul_zero _ _)
  exact Or.inr ⟨_,orbitLine_base (dual_classical ht) d,orbitLine_admissible _ d,rfl⟩

theorem summand_complex_nonzero (he : AdmissibleBundle E)
    (h : OrbitSummand ht (E.fibre (classical_family _ hs)) j w) :
    (1 : ℂ) ⊗ₜ[ℤ] w ≠ 0 ↔ w ≠ 0 := by
  rcases orbit_summand_line hd hr hv ht hb hs hs' he h with rfl|⟨d,rfl⟩
  · simp
  exact iff_of_true (linePoint_ne_zero (dual_classical ht) ⟨j,d⟩)
    (fun hz ↦ linePoint_ne_zero (dual_classical ht) ⟨j,d⟩
      ((congrArg (fun y ↦ (1 : ℂ) ⊗ₜ[ℤ] y) hz).trans (TensorProduct.tmul_zero _ _)))

end BMSZ.Homogeneous
