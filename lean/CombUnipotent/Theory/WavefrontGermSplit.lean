import CombUnipotent.Theory.WavefrontGermCompact

/-! # The Haar decomposition used in the compact picture -/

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

abbrev LeviRadical := Levi u × u.frame.native.par.N

def pairMap (p : LeviRadical u) : U.G := p.1.val * p.2.val

/-- In left parabolic coordinates the order is Levi, radical,
compact. The Haar scales are chosen for the measure of the row. -/
structure ProductMeasure (d : TraceTests u) where
  dl : Measure (Levi u)
  [haar : dl.IsHaarMeasure]
  proper : IsProperMap (pairMap u)
  decompose : ∀ F : U.G → ℂ, Continuous F → HasCompactSupport F →
    (∫ g, F g ∂U.dg) =
      ∫ t : U.native.K, ∫ l : Levi u, ∫ n : u.frame.native.par.N,
        F (l.val * n.val * t.val) ∂d.dn ∂dl ∂U.dk

attribute [instance] ProductMeasure.haar

variable (d : TraceTests u) (μ : ProductMeasure u d)

include μ in
theorem levi_closed : IsClosed (Levi u : Set U.G) := by
  have e : pairMap u '' {z | z.2 = 1} = (Levi u : Set U.G) := by
    ext g
    constructor
    · rintro ⟨⟨l,n⟩,(h : n = 1),rfl⟩
      subst n
      change l.val * 1 ∈ Levi u
      rw [mul_one]
      exact l.prop
    intro hg
    exact ⟨(⟨g,hg⟩,1),rfl,mul_one _⟩
  rw [← e]
  exact μ.proper.isClosedMap _ (isClosed_eq continuous_snd continuous_const)

include μ in
theorem support_pair {f : U.G → ℂ} (hs : HasCompactSupport f) :
    ∃ S : Set (LeviRadical u), IsCompact S ∧
      ∀ (k t : U.native.K) (l : Levi u) (n : u.frame.native.par.N),
        f (k.val⁻¹ * l.val * n.val * t.val) ≠ 0 → (l,n) ∈ S := by
  let r (z : (U.native.K × U.G) × U.native.K) := z.1.1.val * z.1.2 * z.2.val⁻¹
  have hr : Continuous r := by unfold r; fun_prop
  have hc := ((isCompact_univ.prod hs.isCompact).prod isCompact_univ).image hr
  refine ⟨_,μ.proper.isCompact_preimage hc,?_⟩
  intro k t l n h
  let g := k.val⁻¹ * l.val * n.val * t.val
  have hg : g ∈ Function.support f := h
  refine ⟨((k,g),t),⟨⟨Set.mem_univ _,subset_tsupport f hg⟩,Set.mem_univ _⟩,?_⟩
  change k.val * (k.val⁻¹ * l.val * n.val * t.val) * t.val⁻¹ = l.val * n.val
  group

end BMSZ.Theory.WavefrontRow.Incidence.Germs
