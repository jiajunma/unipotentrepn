import CombUnipotent.Theory.WavefrontColumnTestNative
import CombUnipotent.Theory.WavefrontColumnTestRestrict

/-! # The radical integral as a compact average in each actual row -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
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

theorem radical_jets {f : U.G → ℂ} (hf : Jets f)
    {S : Set u.frame.native.par.N} (hS : IsCompact S)
    (he : ∀ l k, ∀ n ∉ S, integrand u f l k n = 0) :
    Jets (fun l ↦ ∫ k, ∫ n, integrand u f l k n ∂dn ∂U.dk) := by
  let : SecondCountableTopology u.frame.native.par.N :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.par.N : Set U.G))
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let ds := dn.comap (Subtype.val : S → u.frame.native.par.N)
  let : IsFiniteMeasure ds := compact_restriction dn hS
  let a (p : U.native.K × S) := p.1.val⁻¹
  let b (p : U.native.K × S) := p.2.val.val * p.1.val
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hs := native_average u (U.dk.prod ds) hf ha hb
  have eq (l : Levi u) :
      (∫ p, f (a p * l.val * b p) ∂U.dk.prod ds) =
      ∫ k, ∫ n, integrand u f l k n ∂dn ∂U.dk := by
    have hi : Continuous (fun p ↦ f (a p * l.val * b p)) :=
      hf.continuous.comp ((ha.mul continuous_const).mul hb)
    rw [integral_prod _ (hi.integrable_of_hasCompactSupport (.of_compactSpace _))]
    apply integral_congr_ae
    refine Eventually.of_forall fun k ↦ ?_
    simpa only [a,b,integrand,mul_assoc] using restrict_integral dn hS
      (integrand u f l k) (he l k)
  simpa only [eq] using hs

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
