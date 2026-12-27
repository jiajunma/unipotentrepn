import CombUnipotent.Analysis.IntegralCycleFamilyBar
import CombUnipotent.Analysis.OpenCellClosureWords

/-! # Transport of weak differentiability and compact Sobolev seminorms -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Bar
open OpenCell.Closure Filter Topology

variable {G E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  {S : G → E →L[ℂ] E} {P : Set (ℝ → G)}

local instance : UniformSpace (Bar E) := ‹UniformSpace E›

def transport (T : E →L[ℂ] E) : Bar E →L[ℂ] Bar E :=
  toBar.comp (T.comp ofBar)

/-- The conjugate of every scalar matrix coefficient is again a scalar
coefficient on the original space. -/
theorem weak (h : WeakOn S P) : WeakOn (fun g ↦ transport (S g)) P := by
  intro d hd x L
  let l : E →L[ℂ] ℂ := (starL ℂ).toContinuousLinearMap.comp (L.comp toBar)
  have hh := Complex.conjCLE.contDiff.comp (h d hd (ofBar x) l)
  have he : (Complex.conjCLE ∘ (fun t ↦ l ((S ∘ d) t (ofBar x)))) =
      fun t ↦ L (transport (S (d t)) x) := by
    funext t
    exact star_star (L (transport (S (d t)) x))
  rw [he] at hh
  exact hh

theorem word {T} (h : Word S P T) : Word (fun g ↦ transport (S g)) P (transport T) := by
  induction h with
  | identity => exact .identity
  | @derivative p T hp hd =>
    refine .derivative hp (fun x ↦ ?_)
    have ht := (toBar.continuous.tendsto _).comp (hd (ofBar x))
    simp only [Function.comp_def,delta,map_smulₛₗ,map_sub,map_inv₀,Complex.conj_ofReal] at ht
    exact ht
  | comp _ _ ht hr => exact .comp ht hr

/-- Every seminorm on the conjugate is controlled by the same finite
list of differential words, with exactly the original constant. -/
theorem smooth {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    {j : E →L[ℂ] Q} (h : SmoothTopology S P (normA j)) :
    SmoothTopology (fun g ↦ transport (S g)) P (normD (j.comp ofBar)) := by
  constructor
  intro p hp
  obtain ⟨n,T,c,hc,hw,hb⟩ := h.out (p.comp toBar.toLinearMap) (hp.comp toBar.continuous)
  exact ⟨n,fun i ↦ transport (T i),c,hc,fun i ↦ word (hw i),
    fun a r hr ha ↦ hb (ofBar a) r hr ha⟩

end Bar

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
