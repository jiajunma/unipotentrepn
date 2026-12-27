import CombUnipotent.Analysis.SphericalRootsRootWord
import CombUnipotent.Analysis.CartanOrthogonal

/-! # One native matrix model for Cartan integration and spherical estimates -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Polar Polar.Lie MeasureTheory
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R s : Signature}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}

abbrev length (R : Signature) := Fintype.card R.Positive

def order (R : Signature) : Order R (length R) :=
  gradedOrder (R := R) (Fintype.equivFin _).symm

theorem sorted (R : Signature) : Monotone (w (order R) (height R)) :=
  gradedOrder_mono _

abbrev basis (h : Matched C R) := h.orthonormal h.seed

variable [IsTopologicalGroup G]

def nativeGerm (h : Matched C R) (hn : M.Native) :=
  (path M (basis h) hn (order R)).observable.germ

/-- Root subgroups in the native group and a condition on components.
The torus, the ambient positive-root group, its torus projection, the
orthogonal adjoint frame and the Haar formula are all supplied by the model. -/
structure Setup (M : C.MatrixModel G) (R : Signature) where
  matched : Matched C R
  native : M.Native
  word : RootWord (realization M matched.seed (basis matched) native) M.compact
    (nativeGerm matched native) (sorted R)
  meets : Meets (compactPart ((nativeGerm matched native).chart (sorted R)) M.compact)

namespace Setup
variable (X : Setup M R)

abbrev torus := X.matched.seed.radial M

abbrev triangular := (axis M X.matched.seed X.native).B

include X in
theorem count : SecondCountableTopology G := by
  let I := Fin (Module.finrank ℂ V)
  have : SecondCountableTopology (Matrix I I ℂ) := by
    change SecondCountableTopology (I → I → ℂ)
    infer_instance
  exact X.native.secondCountableTopology

include X in
theorem compact : CompactSpace M.compact :=
  isCompact_iff_compactSpace.mp (X.native.compact R X.matched.fits)

variable [T2Space G]

def presentation : letI := X.count; letI := X.compact
    Presentation R X.triangular M.compact (length R)
      (Module.finrank ℝ (central X.matched.seed) + R.rank) := by
  have := X.count
  have := X.compact
  exact X.word.presentation
    (adapted M (basis X.matched) X.native (X.matched.orthogonalFrame X.matched.seed M X.native))
    (fun _ h ↦ h) X.meets

theorem axis_eq (t : Coord R.rank) : letI := X.count; letI := X.compact
    ClassicalRoots.axis X.presentation.chart t = X.torus t :=
  X.word.path.observable.germ.axis (sorted R) t

omit [T2Space G] in
theorem factors (g : G) : M.coord R X.matched.fits g ∈ Polar.ordered R ∧
    ∃ k l : M.compact, g = (k:G) * X.torus (M.coord R X.matched.fits g) * l := by
  obtain ⟨k,l,t,ht,rfl⟩ := X.matched.seed.decomposes M X.matched.fits g
  rw [M.coord_compact,X.matched.seed.coord M X.matched.fits ht.1 ht.2]
  exact ⟨ht,k,l,rfl⟩

def iwasawa : ANCoordinates X.triangular M.compact := by
  have := X.count
  have := X.compact
  exact X.presentation.iwasawa

variable [MeasurableSpace G] [BorelSpace G]

def spherical : G → ℝ := by
  have := X.count
  have := X.compact
  exact X.presentation.spherical

def profile : Coord R.rank → ℝ := by
  have := X.count
  have := X.compact
  exact X.presentation.profile

theorem integral (g : G) : letI := X.compact
    X.spherical g = ∫ k : M.compact,
      Real.exp (half R ((axis M X.matched.seed X.native).H (X.iwasawa.β (k*g))))
        ∂probability M.compact := by
  have := X.count
  have := X.compact
  exact X.presentation.integral g

theorem estimate : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ R.chamber,
    Real.exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) ≤ X.spherical (X.torus t) ∧
      X.spherical (X.torus t) ≤ c * poly X.word.ps.length t *
        Real.exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) := by
  have := X.count
  have := X.compact
  obtain ⟨c,hc,h⟩ := X.presentation.estimate
  refine ⟨c,hc,fun t ht ↦ ?_⟩
  specialize h t ht
  rw [X.axis_eq] at h
  have he : X.presentation.word.factors.length = X.word.ps.length := List.length_map X.word.rewrite.letter
  rw [he] at h
  exact h

def hc : HC R.kind.alpha R.kind.beta (R.kind.nu R.dim) X.profile := by
  have := X.count
  have := X.compact
  exact X.presentation.hc

theorem identify (g : G) : X.profile (M.coord R X.matched.fits g) = X.spherical g := by
  have := X.count
  have := X.compact
  refine X.presentation.identify (M.coord R X.matched.fits) (fun y ↦ ?_) g
  rw [X.axis_eq]
  exact ⟨ordered_subset R (X.factors y).1,(X.factors y).2⟩

theorem formula : letI := X.compact
    XiFormula (probability M.compact) X.spherical := by
  have := X.count
  have := X.compact
  exact X.presentation.formula

variable {dg : Measure G} [dg.IsHaarMeasure] {μ : ℝ}

def radial (hdual : R.kind = s.kind.dual) (hsize : R.kind.nu R.dim ≤ s.dim)
    (hover : R.kind.nu R.dim + R.kind.extra - s.dim < μ) {U : Coord R.rank → ℝ}
    (hU : ExpBound (growth R.kind.alpha R.kind.beta (R.kind.nu R.dim) μ) U) :
    letI := X.count; letI := X.compact; letI := X.presentation.chart.local_B
    Radial X.presentation.atlas.root dg s μ := by
  have := X.count
  have := X.compact
  let F := X.matched.formula M X.native dg
  refine X.presentation.radial F.subset F.pos F.cartan (fun g ↦ ?_) hdual hsize hover hU
  rw [X.axis_eq]
  exact X.factors g

end Setup
end BMSZ.Analysis.Positive.ClassicalRoots.Native
