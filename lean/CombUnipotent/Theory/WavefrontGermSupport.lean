import CombUnipotent.Theory.WavefrontGermClosed

/-! # A common compact set for the radical integrals at fixed Levi coordinate -/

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

def integrand (f : U.G → ℂ) (l : Levi u) (k : U.native.K)
    (n : u.frame.native.par.N) : ℂ :=
  f (k.val⁻¹ * l.val * n.val * k.val)

theorem integrand_cont {f : U.G → ℂ} (hf : Continuous f) (l : Levi u) :
    Continuous (Function.uncurry (integrand u f l)) := by
  unfold Function.uncurry integrand
  fun_prop

theorem uniform_support {f : U.G → ℂ} (hf : HasCompactSupport f) (l : Levi u) :
    ∃ S : Set u.frame.native.par.N, IsCompact S ∧
      ∀ k, Function.support (integrand u f l k) ⊆ S := by
  let r (p : U.native.K × U.G) := l.val⁻¹ * p.1.val * p.2 * p.1.val⁻¹
  have hr : Continuous r := by unfold r;fun_prop
  have hc := (isCompact_univ.prod hf.isCompact).image hr
  refine ⟨_,(radical_closed u).isClosedEmbedding_subtypeVal.isCompact_preimage hc,?_⟩
  intro k n hn
  let g := k.val⁻¹ * l.val * n.val * k.val
  have hg : g ∈ Function.support f := hn
  refine ⟨(k,g),⟨Set.mem_univ _,subset_tsupport f hg⟩,?_⟩
  change l.val⁻¹ * k.val * (k.val⁻¹ * l.val * n.val * k.val) * k.val⁻¹ = n.val
  group

end BMSZ.Theory.WavefrontRow.Incidence.Germs
