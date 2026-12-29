import CombUnipotent.Theory.JAMSNativeDerived

/-! # Uniqueness, change of basis and the original finite-length axes -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.GoodOscillator BMSZ.Analysis.Polar.Lie
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.Orbit BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.InducedUnitary

theorem classical_derived_test {s : Signature} {b : BasisAt s} (hb : Adapted b) {X : Action
    (standardGroup s).G} (h : SmoothModerate (standardGroup s) (operators X)) :
    Differentiates (classicalMatrix b) X (classicalDerived hb (X := X) h) := by
  unfold classicalDerived
  exact (classical_differential_exists hb (X := X) h).exists.choose_spec

theorem classical_derived_unique {s : Signature} {b : BasisAt s} (hb : Adapted b) {X : Action
    (standardGroup s).G} (h : SmoothModerate (standardGroup s) (operators X)) {D : (family
    s.kind).U s.dim →ₐ[ℂ] Module.End ℂ X.V} (hD : Differentiates (classicalMatrix b) X D) :
    D = classicalDerived hb (X := X) h := by
  unfold classicalDerived
  exact (classical_differential_exists hb (X := X) h).unique hD
    (classical_differential_exists hb (X := X) h).exists.choose_spec

theorem classical_derived_change {s : Signature} {b : BasisAt s} (hb : Adapted b) {X : Action
    (standardGroup s).G} (h : SmoothModerate (standardGroup s) (operators X)) {c : BasisAt s} (hc :
    Adapted c) :
    classicalDerived hc (X := X) h = (classicalDerived hb (X := X) h).comp ((family
      s.kind).fullAction s.dim (basisTransition hb hc)).toAlgHom := by
  have H := classical_differential_exists hc (X := X) h
  exact H.unique H.exists.choose_spec
    (transport_differential (f := family s.kind) (n := s.dim)
      (m := classicalMatrix b) (m₁ := classicalMatrix c) (X := X)
      (d := classicalDerived hb (X := X) h) (basisTransition hb hc)
      (fun g ↦ classicalMatrix_change b c g)
      (classical_differential_exists hb (X := X) h).exists.choose_spec)

theorem classical_derived_axes {s : Signature} {b : BasisAt s} (hb : Adapted b) {X : Action
    (standardGroup s).G} (h : SmoothModerate (standardGroup s) (operators X)) (D :
    BMSZ.Analysis.SectionTen.Moment.Differential ((standardGroup s).native.paths
    (standardGroup_cover s).finite) (operators X)) :
    ∀ i, ∃ x : (family s.kind).Lie s.dim, x.val = nativeCoordinates b
      (BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension.directions i) ∧ D.atLine i =
      (classicalDerived hb (X := X) h) (ι ℂ x) := by
  letI : PolynormableSpace ℂ X.V := h.poly
  letI : SeparatingDual ℂ X.V := BMSZ.Analysis.SectionTen.Moment.separating
  intro i
  let c := ((standardGroup s).native.paths (standardGroup_cover s).finite).line i
  obtain ⟨x, hx, hu⟩ :=
    (classical_differential_exists hb (X := X) h).exists.choose_spec c
      (native_axis_direction s i)
  refine ⟨x, ?_, ?_⟩
  · apply Matrix.ext
    intro j k
    exact (hx j k).unique
      (matrix_entries_velocity (m := classicalMatrix b)
        (standardGroup s).native.represent (nativeCoordinates b)
        (native_coordinates_group b) (c := c)
        ((standardGroup s).native.paths_strict
          (standardGroup_cover s).finite i).hasDerivAt j k)
  · apply LinearMap.ext
    intro u
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    exact (D.deriv i u L).unique (hu u L)

end BMSZ.Theory.Paper.JAMS.Family
