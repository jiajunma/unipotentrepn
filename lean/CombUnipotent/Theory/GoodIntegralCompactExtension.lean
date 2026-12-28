import CombUnipotent.Theory.GoodIntegralCompactSeed

/-! # The full scalar values are forced by compact restriction -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

namespace CompactSeed

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  (S : CompactSeed u ψ E)

/-- This also verifies compatibility on different factorizations
of the same point of the group. -/
theorem compatible (x : E) :
    Extension.Compatible R.native.K.subtype (u.frame.native.char ψ) (S.compact x) := by
  intro t a b ha
  let i := R.native.K.subtype
  have h : i (a*b⁻¹) = t.val := by
    rw [map_mul,map_inv,show i a = t.val * i b from ha,mul_inv_cancel_right]
  let p : u.frame.native.large.comap i :=
    ⟨a*b⁻¹,show i (a*b⁻¹) ∈ u.frame.native.large from h.symm ▸ t.prop⟩
  have hp : i.subgroupComap u.frame.native.large p = t := Subtype.ext h
  have e := ((S.full (S.compact x)).mp (Set.mem_range_self x)).2 p b
  change S.compact x (a*b⁻¹*b) =
    u.frame.native.char ψ (i.subgroupComap u.frame.native.large p) * S.compact x b at e
  rwa [inv_mul_cancel_right,hp] at e

def value (x : E) : R.G → ℂ :=
  Extension.extendsByZero R.native.K.subtype (u.frame.native.char ψ) (S.compact x)

theorem base (x : E) (a : R.native.K) :
    S.value x (R.native.K.subtype a) = S.compact x a :=
  congrFun (Extension.base (S.compatible x)) a

theorem formula (x : E) (p : u.frame.native.large) (a : R.native.K) :
    S.value x (p.val * R.native.K.subtype a) =
      u.frame.native.char ψ p * S.compact x a :=
  Extension.eval (S.compatible x) p a

theorem left (x : E) (p : u.frame.native.large) (g : R.G) :
    S.value x (p.val * g) = u.frame.native.char ψ p * S.value x g :=
  (Extension.section_of_compatible (S.compatible x)).left p g

theorem eval (g : R.G) : ∃ e : E →L[ℂ] ℂ, ∀ x, e x = S.value x g := by
  obtain ⟨p,a,rfl⟩ := u.frame.native.decompose g
  exact ⟨u.frame.native.char ψ p • (ContinuousMap.evalCLM ℂ a).comp S.compact,
    fun x ↦ (S.formula x p a).symm⟩

end CompactSeed

end Directional

end BMSZ.Theory.GoodIntegral
