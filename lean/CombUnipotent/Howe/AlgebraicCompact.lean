import CombUnipotent.Howe.PolynomialAction
import CombUnipotent.Howe.AlgebraicRankAverage
import CombUnipotent.Howe.TensorRelation

/-!
# Both polynomial actions on the inverse images of the compact groups

The restriction uses each given cover, with the vacuum included.
Polynomial coefficients after the second twist give local finiteness.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

open Analysis.SectionTen.HarishChandra OrbitFibre.Regular

variable {r : G →* End ℂ X}

theorem Rational.compact_orbits (h : Rational s r) (x : X) :
    FiniteDimensional ℂ (orbit (r.comp s.realCompact.subtype) x) := by
  obtain ⟨_,_,ha,hb,he⟩ := h x
  obtain ⟨A,_,hA⟩ := HC.finite_values ha
  obtain ⟨B,_,hB⟩ := HC.finite_values hb
  apply Submodule.finiteDimensional_of_le (S₂ := A ⊔ B)
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  have hf := (A ⊔ B).smul_mem (s.vacuum g.val⁻¹)
    (show s.vacuum g.val • r g.val x ∈ A ⊔ B by
      rw [he]; exact Submodule.add_mem_sup (hA _) (B.smul_mem _ (hB _)))
  rw [← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul] at hf
  exact hf

theorem Rational.local_action [TopologicalSpace s.realCompact] (h : Rational s r)
    (hc : CompactCoordinates s) :
    Orbits.LocallyFinite (r.comp s.realCompact.subtype) :=
  Orbits.local_of_orbit (h.weak hc) h.compact_orbits

namespace Model
variable (Z : Model s t α β b)

def polynomialSource : G →* Module.End ℂ (Pol ι) where
  toFun := Z.actions.linearAction
  map_one' := LinearMap.ext (Z.actions.one (LinearMap.ker_eq_bot.mpr Z.chart.injective))
  map_mul' g k := LinearMap.ext
    (Z.actions.mul (LinearMap.ker_eq_bot.mpr Z.chart.injective) g k)

theorem source_rational (hs : ClassicalCover s) : Rational s Z.polynomialSource := by
  intro p
  obtain ⟨f,hf,h⟩ := Z.actions.polynomial (LinearMap.ker_eq_bot.mpr Z.chart.injective) p
  obtain ⟨u,hu⟩ := hs.square
  have hu' : Scalar (fun z ↦ MvPolynomial.eval z u) := ⟨u,fun _ ↦ rfl⟩
  refine ⟨_,_,Expression.smul hu' hf,Expression.constant 0,fun g ↦ ?_⟩
  change s.vacuum g • a g p =
    ev (s.rep g).toLinearMap u • f (Infinitesimal.point (s.rep g).toLinearMap) + s.vacuum g • 0
  rw [h,hu,smul_smul,pow_two,smul_zero,add_zero]

def sourceReal : s.realCompact →* End ℂ (Pol ι) :=
  Z.polynomialSource.comp s.realCompact.subtype

def targetReal : t.realCompact →* End ℂ (Pol ι) :=
  Z.polynomialCompact.comp t.realCompact.subtype

theorem source_grade (n : ℕ) (k : s.realCompact) (p : Pol ι) (h : p ∈ Slot ι n) :
    Z.sourceReal k p ∈ Slot ι n := by
  obtain ⟨_,_,he⟩ := Z.actions.source k.val
  exact degree_of_pull he n ⟨p,h⟩

theorem target_grade (n : ℕ) (k : t.realCompact) (p : Pol ι) (h : p ∈ Slot ι n) :
    Z.targetReal k p ∈ Slot ι n := by
  obtain ⟨_,_,he⟩ := Z.actions.target k.val
  exact degree_of_pull he n ⟨p,h⟩

end Model
end BMSZ.AC
