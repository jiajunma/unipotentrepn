import CombUnipotent.Theory.WavefrontGermSplit

/-! # A compact majorant independent of the compact coordinates -/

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

variable (d : TraceTests u) (μ : ProductMeasure u d)

def entry (f : U.G → ℂ) (φ : Levi u → ℂ)
    (l : Levi u) (k : U.native.K) (n : u.frame.native.par.N) : ℂ :=
  f (k.val⁻¹ * l.val * n.val * k.val) * φ l

theorem joint_entry (f : d.target.test) {φ : Levi u → ℂ} (hφ : Continuous φ) :
    Integrable (fun z : (Levi u × U.native.K) × u.frame.native.par.N ↦
      entry u f.val φ z.1.1 z.1.2 z.2) ((μ.dl.prod U.dk).prod d.dn) := by
  let : LocallyCompactSpace (Levi u) := (levi_closed u d μ).locallyCompactSpace
  let : LocallyCompactSpace u.frame.native.par.N := (radical_closed u).locallyCompactSpace
  let : SecondCountableTopology (Levi u) :=
    inferInstanceAs (SecondCountableTopology (Levi u : Set U.G))
  let : SecondCountableTopology u.frame.native.par.N :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.par.N : Set U.G))
  have hc := d.cont f
  have he : Continuous (fun z : (Levi u × U.native.K) × u.frame.native.par.N ↦
      entry u f.val φ z.1.1 z.1.2 z.2) := by unfold entry;fun_prop
  obtain ⟨S,hS,h⟩ := support_pair u d μ (d.compact f)
  let r (z : LeviRadical u × U.native.K) := ((z.1.1,z.2),z.1.2)
  have hr : Continuous r := by unfold r;fun_prop
  apply he.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact ((hS.prod isCompact_univ).image hr)
  rintro ⟨⟨l,k⟩,n⟩ hn
  refine ⟨((l,n),k),⟨h k k l n ?_,Set.mem_univ _⟩,rfl⟩
  exact left_ne_zero_of_mul hn

end BMSZ.Theory.WavefrontRow.Incidence.Germs
