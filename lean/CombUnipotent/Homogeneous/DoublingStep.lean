import CombUnipotent.Homogeneous.DoubleLifts
import CombUnipotent.AC.Second

/-! # The two geometric predictions on full stabilizer classes -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

open LiftClasses

/-- Two sets of three actual classes, with both upper bounds defined by the
geometric construction. Only the spaces, the maps and the classes are recorded
here. The inequalities and the weak sum enter the comparison separately. -/
inductive DoublingStep : ∀ a d : LiftClasses, (a.B.K →+ d.B.K) → Prop where
  | pair {V W U G H K : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
      [FiniteDimensional ℂ U] [Group G] [Group H] [Group K]
      {C : ClassicalSpace V} {P : ClassicalSpace W} {R : ClassicalSpace U}
      {s : Cover G C} {t : Cover H P} {r : Cover K R} {b : Analysis.Kind} {xs : DualPart}
      (hd : P.IsHoweDual C) (hb : Realizes P b) (hr : R.IsHoweDual P)
      (hG : Good b xs (finrank ℂ V)) (hp : Partition (Orbit.orthogonal b) xs)
      (hn : 2 ≤ xs.sum)
      (hz : R.gradingSignature = C.gradingSignature + SYD.eqPair (kappa b xs.sum (finrank ℂ V)))
      {D : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ AC.KGroup (dualCover t) xs}
      {M : AC.KGroup (dualCover t) xs →+ AC.KGroup (dualCover r) (doubledOrbit b xs (finrank ℂ V))}
      (hD : AC.OnGenerators D) (hM : AC.OnGenerators M)
      (x : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)))
      (y₁ y₂ y₃ : AC.KGroup (dualCover t) xs)
      (z₁ z₂ z₃ : AC.KGroup (dualCover r) (doubledOrbit b xs (finrank ℂ V))) :
      DoublingStep (stabilizers (dualCover t) (orbitRanks P xs) y₁ y₂ y₃ (D x))
        (stabilizers (dualCover r) (orbitRanks R (doubledOrbit b xs (finrank ℂ V)))
          z₁ z₂ z₃ (M y₁)) M

variable {a d : LiftClasses} {M : a.B.K →+ d.B.K}

theorem step_detects (h : DoublingStep a d M) :
    d.predicted = M a.integral ∧ Monotone M ∧ AC.Detects a d M := by
  cases h with
  | pair hd hb hr hG hp hn hz hD hM x _ _ _ _ _ _ =>
    refine ⟨rfl,monotone_on_generators _ hM,?_⟩
    exact fun _ hy hle he ↦ integral_second hd hb hr hG hp hn hz hD hM x hy hle he

variable {I : Type} (S : Finset I) (A D : I → LiftClasses)
  (L : ∀ i, (A i).B.K →+ (D i).B.K)

/-- The finite comparison for actual geometric predictions. The two chains
of upper estimates and one weak total suffice, including a family in which
the underlying groups vary with the index. -/
theorem geometric_comparison
    (h : ∀ i ∈ S, DoublingStep (A i) (D i) (L i))
    (h₁ : ∀ i ∈ S, (A i).Upper ∧ 0 ≤ (A i).integral)
    (h₂ : ∀ i ∈ S, (D i).Upper)
    (he : (∑ i ∈ S, (D i).weak (D i).integral) =
      ∑ i ∈ S, (D i).weak (L i (A i).predicted)) :
    ∀ i ∈ S, (A i).Agree ∧ (D i).Agree :=
  AC.second_comparison S A D L h₁
    (fun i hi ↦ ⟨h₂ i hi,(step_detects (h i hi)).1⟩)
    (fun i hi ↦ (step_detects (h i hi)).2) he

end BMSZ.Homogeneous
