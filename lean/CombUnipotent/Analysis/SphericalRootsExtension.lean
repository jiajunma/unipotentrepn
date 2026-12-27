import CombUnipotent.Analysis.SphericalRootsCoveredXi

/-! # Matrix inputs and compact extensions of classical groups -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
  {V₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [FiniteDimensional ℂ V₀]
  {C : ClassicalSpace V₀} {M : C.MatrixModel H} {a s : Signature} {μ : ℝ}

namespace Native
open Polar.Lie

structure Extension (G : Type*) [Group G] [TopologicalSpace G]
    (M : C.MatrixModel H) (a : Signature) where
  cover : Cover G H
  matched : Matched C a
  native : M.Native

/-- Numerical data and a coefficient majorant on the source. -/
structure Control (a s : Signature) (μ : ℝ) where
  dual : a.kind = s.kind.dual
  size : a.kind.nu a.dim ≤ s.dim
  over : a.kind.nu a.dim + a.kind.extra - s.dim < μ
  U : Coord a.rank → ℝ
  growth : ExpBound (growth a.kind.alpha a.kind.beta (a.kind.nu a.dim) μ) U

namespace Extension

def linear (h : Matched C a) (hn : M.Native) : Extension H M a :=
  ⟨Cover.identity H,h,hn⟩

variable (D : Extension G M a) [T2Space H]

def model : Setup M a := setup D.matched D.native

abbrev K := M.compact.comap D.cover.proj

def coord := M.coord a D.matched.fits ∘ D.cover.proj

omit [T2Space H] [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem origin : D.coord 1 = 0 := by
  rw [coord,Function.comp_apply,map_one]
  exact (M.coord_zero _ _ 1).mpr M.compact.one_mem

omit [T2Space H] [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem compact_coord (k l : D.K) (g : G) :
    D.coord ((k:G) * g * l) = D.coord g := by
  rw [coord,Function.comp_apply,Function.comp_apply,map_mul,map_mul]
  exact M.coord_compact _ _ (D.cover.proj.subgroupComap _ k) (D.cover.proj.subgroupComap _ l) _

omit [T2Space H] [IsTopologicalGroup H] in
theorem compact : CompactSpace D.K := by
  have : CompactSpace M.compact := isCompact_iff_compactSpace.mp (D.native.compact a D.matched.fits)
  exact D.cover.compact_preimage _

include D in
theorem localG [T2Space G] : LocallyCompactSpace G := by
  have := D.model.count
  have := D.model.compact
  have := D.model.presentation.localG
  exact D.cover.local_compact

variable [MeasurableSpace H] [BorelSpace H]

def profile : Coord a.rank → ℝ := D.model.profile

def hc : HC a.kind.alpha a.kind.beta (a.kind.nu a.dim) D.profile := D.model.hc

def spherical : G → ℝ := D.model.spherical ∘ D.cover.proj

omit [IsTopologicalGroup G] in
theorem identify (g : G) : D.profile (D.coord g) = D.spherical g := D.model.identify _

variable [MeasurableSpace G] [BorelSpace G]

theorem formula : letI := D.compact
    XiFormula (probability D.K) D.spherical := by
  have := D.model.count
  have := D.model.compact
  exact D.cover.formula D.model.formula

theorem integral (g : G) : letI := D.compact
    D.spherical g = ∫ k : D.K,
      Real.exp (half a ((axis M D.matched.seed D.native).H
        (D.model.iwasawa.β (D.cover.proj ((k:G) * g)))))
          ∂probability D.K := by
  have := D.model.count
  have := D.model.compact
  have := D.compact
  let f (k : M.compact) := Real.exp (half a ((axis M D.matched.seed D.native).H
    (D.model.iwasawa.β ((k:H) * D.cover.proj g))))
  have hf : Continuous f := Real.continuous_exp.comp ((half a).continuous.comp
    ((axis M D.matched.seed D.native).H_cont.comp
      (D.model.iwasawa.cont_β.comp (continuous_subtypeVal.mul continuous_const))))
  rw [spherical,Function.comp_apply,D.model.integral]
  simp only [map_mul]
  exact (D.cover.average f hf).symm

variable (dg : Measure G) [dg.IsHaarMeasure]

include D in
theorem plane : PlaneGeometry a dg := by
  have := D.model.count
  have := D.model.compact
  exact D.cover.plane D.model.presentation.chart D.model.iwasawa dg

def haar : Symplectic.Formula a D.coord dg :=
  Polar.cover_haar D.cover.proj D.cover.cont D.cover.openMap D.cover.onto D.cover.compact dg
    (D.native.continuous_coord a D.matched.fits).measurable (D.matched.formula M D.native)

include D in
theorem inv [T2Space G] [SecondCountableTopology G] : dg.IsInvInvariant := by
  have := D.model.count
  have := D.model.compact
  have := D.model.presentation.localG
  have := D.model.presentation.chart.local_B
  have := D.cover.push dg
  have := D.model.presentation.atlas.root.right (dg.map D.cover.proj)
  have := D.cover.right dg
  have := D.localG
  exact inversion dg

end Extension
end Native
end BMSZ.Analysis.Positive.ClassicalRoots
