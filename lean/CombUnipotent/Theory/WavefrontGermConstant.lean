import CombUnipotent.Theory.WavefrontGermAbsolute

/-! # Construction of the normalized constant term on test functions -/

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

def term (dn : Measure u.frame.native.par.N) (f : U.G → ℂ) (l : Levi u) : ℂ :=
  (Real.sqrt (delta u l) : ℂ) * ∫ k, ∫ n, integrand u f l k n ∂dn ∂U.dk

/-- The test function convention includes the usual fact that the
constant term is again a test function. No character identity appears. -/
structure TraceTests where
  source : CharacterSpace (Levi u)
  target : CharacterSpace U.G
  dn : Measure u.frame.native.par.N
  [haar : dn.IsHaarMeasure]
  cont : ∀ f : target.test, Continuous f.val
  compact : ∀ f : target.test, HasCompactSupport f.val
  member : ∀ f : target.test, term u dn f.val ∈ source.test

attribute [instance] TraceTests.haar

variable (d : TraceTests u)

theorem term_add (f g : d.target.test) :
    term u d.dn (f+g).val = term u d.dn f.val + term u d.dn g.val := by
  funext l
  have h (k : U.native.K) :
      (∫ n, integrand u (f+g).val l k n ∂d.dn) =
        (∫ n, integrand u f.val l k n ∂d.dn) + ∫ n, integrand u g.val l k n ∂d.dn :=
    integral_add (inner_integrable u d.dn (d.cont f) (d.compact f) l k)
      (inner_integrable u d.dn (d.cont g) (d.compact g) l k)
  simp only [term,h,integral_add (outer_integrable u d.dn (d.cont f) (d.compact f) l)
      (outer_integrable u d.dn (d.cont g) (d.compact g) l),mul_add,Pi.add_apply]

theorem term_smul (a : ℂ) (f : d.target.test) :
    term u d.dn (a • f).val = a • term u d.dn f.val := by
  funext l
  simp only [term,integrand,Submodule.coe_smul_of_tower,Pi.smul_apply,integral_const_mul,smul_eq_mul]
  ring

def TraceTests.constant : d.target.test →ₗ[ℂ] d.source.test where
  toFun f := ⟨_,d.member f⟩
  map_add' f g := Subtype.ext (term_add u d f g)
  map_smul' a f := Subtype.ext (term_smul u d a f)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
