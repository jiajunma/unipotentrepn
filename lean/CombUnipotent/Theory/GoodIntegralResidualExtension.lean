import CombUnipotent.Theory.GoodIntegralResidualFinite

/-! # Recombining the closed submodule with its quotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Residual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot FullBound

open ClassicalGroup StarExact
variable {U : ClassicalGroup} {a : U.CoverData} {ys : DualPart}
  {X Z : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  [IsTopologicalAddGroup Z] [SeparatingDual ℂ X] [SeparatingDual ℂ Z] [T2Space Z]
  {t : U.G → X →L[ℂ] X} {Y : Sections U} {r : U.G →* (Z →L[ℂ] Z)}

/-- Exactness at the level of compact finite vectors suffices. The
first map may have a kernel, and its image need not be closed. -/
theorem extension (hX : Controlled a ys t)
    (hs : ∀ x, Continuous fun k ↦ t (U.native.K.subtype k)⁻¹ x)
    (ha : Accepts U.dk (fun k ↦ (U.native.K.subtype k)⁻¹) t {κ | Continuous κ})
    {G : Layers U.V Y.X}
    (g : Layers.Good (U.native.paths a.finite) U.native.K.subtype Y.τ G)
    (hY : Layers.Admits U.dk U.native.K.subtype Y.τ)
    (hZ : Controlled a ys r)
    (j : X →L[ℂ] Y.X) (hj : ∀ g x, j (t g x) = Y.τ g (j x))
    (q : Y.X →L[ℂ] Z) (hq : Function.Surjective q)
    (he : ∀ g y, q (Y.τ g y) = r g (q y))
    (hz : ∀ x, q (j x) = 0)
    (hf : ∀ y, q y = 0 → FiniteOrbit U.native.K.subtype Y.τ y → y ∈ Set.range j) :
    Controlled a ys Y.τ := by
  have := hY.dual
  obtain ⟨A,ha',f⟩ := g.explicit_image hY.strong hY.average q hq he
  have hu := G.preserves_ker q.toLinearMap A.act ha'
  have hU := g.cut_good q.isClosed_ker (kernel_stable he) hu
  have hv := (hY.subspace q.ker q.isClosed_ker (kernel_stable he)).dual
  let J := j.codRestrict q.ker (fun x ↦ LinearMap.mem_ker.mpr (hz x))
  have hJ (l x) : J (t l x) = restricted Y.τ q.ker (kernel_stable he) l (J x) :=
    Subtype.ext (hj l x)
  have he' : ∀ y, FiniteOrbit U.native.K.subtype
      (restricted Y.τ q.ker (kernel_stable he)) y → y ∈ Set.range J := by
    intro y hy
    obtain ⟨x,hx⟩ := hf y.val y.prop (Layers.orbit_of_sub (kernel_stable he) hy)
    exact ⟨x,Subtype.ext hx⟩
  have hr := through_finite hX hs ha J hJ he' hU
  obtain ⟨N,n,hN⟩ := hZ
  refine ⟨G,g,fun T hT ↦ ?_⟩
  change Moment.point T ∈ Module.support (Poly U.V) G.Gr at hT
  have hh := Module.support_of_exact (LinearMap.exact_iff.mpr (G.graded_exact _ _ ha').symm)
    (G.cut_injective _ hu) (G.onto_image _ _ ha')
  rw [hh] at hT
  exact hT.elim (hr T) (fun h ↦ hN T (Weak.support_le f n h))

end BMSZ.Theory.GoodIntegral.Residual
