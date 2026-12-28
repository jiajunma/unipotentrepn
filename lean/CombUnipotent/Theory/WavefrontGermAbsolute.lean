import CombUnipotent.Theory.WavefrontGermSupport

/-! # Absolute convergence of both integrations in the normalized constant term -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

variable (dn : Measure u.frame.native.par.N) [dn.IsHaarMeasure]

theorem inner_integrable {f : U.G → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (l : Levi u) (k : U.native.K) : Integrable (integrand u f l k) dn := by
  obtain ⟨S,hS,h⟩ := uniform_support u hs l
  have hc : Continuous (integrand u f l k) :=
    (integrand_cont u hf l).comp (continuous_const.prodMk continuous_id)
  exact hc.integrable_of_hasCompactSupport (.of_support_subset_isCompact hS (h k))

theorem joint_integrable {f : U.G → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (l : Levi u) :
    Integrable (Function.uncurry (integrand u f l)) (U.dk.prod dn) := by
  let : LocallyCompactSpace u.frame.native.par.N := (radical_closed u).locallyCompactSpace
  let : SecondCountableTopology u.frame.native.par.N :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.par.N : Set U.G))
  obtain ⟨S,hS,h⟩ := uniform_support u hs l
  apply (integrand_cont u hf l).integrable_of_hasCompactSupport
  exact .of_support_subset_isCompact (isCompact_univ.prod hS)
    (fun p hp ↦ ⟨Set.mem_univ _,h p.1 hp⟩)

theorem outer_integrable {f : U.G → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (l : Levi u) :
    Integrable (fun k ↦ ∫ n, integrand u f l k n ∂dn) U.dk := by
  let : LocallyCompactSpace u.frame.native.par.N := (radical_closed u).locallyCompactSpace
  let : SecondCountableTopology u.frame.native.par.N :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.par.N : Set U.G))
  exact (joint_integrable u dn hf hs l).integral_prod_left

end BMSZ.Theory.WavefrontRow.Incidence.Germs
