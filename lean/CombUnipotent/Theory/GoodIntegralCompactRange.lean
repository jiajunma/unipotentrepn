import CombUnipotent.Theory.GoodIntegralGroupProduct
import CombUnipotent.Theory.GoodIntegralCompactExtension

/-! # Right translation preserves the compact realization -/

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

theorem orbit (hψ : Continuous ψ) (C : CompactCoordinates R.native.K)
    (hc : Extension.Product {d | Direction d} C.u)
    (x : E) (g : R.G) (y : R.native.K) :
    ContDiff ℝ ∞ (fun z ↦ S.value x (R.native.K.subtype (y * C.u z) * g)) := by
  obtain ⟨m⟩ := native_multiplication u
  let i := R.native.K.subtype
  have hi : Continuous i := continuous_subtypeVal
  let a (z) := i (y * C.u z) * g
  have ha : Continuous a :=
    (hi.comp (continuous_const.mul C.chart)).mul continuous_const
  have hs : ContDiff ℝ ∞ (m.T ∘ a) := by
    simp only [Function.comp_def,a,map_mul]
    exact (contDiff_const.mul
      (word_regular (R := m.T.comp i) (m.cont.comp hi) hc)).mul contDiff_const
  exact smooth_from_compact C m hψ
    ((S.full _).mp (Set.mem_range_self x)).1 (S.formula x) ha hs

theorem exists_translation (hψ : Continuous ψ) (x : E) (g : R.G) :
    ∃ y : E, ∀ a : R.native.K, S.compact y a = S.value x (R.native.K.subtype a * g) := by
  obtain ⟨C,hC⟩ := compact_exists (u := u)
  let f := fun a ↦ S.value x (R.native.K.subtype a * g)
  have hf := S.orbit hψ C hC x g
  have hc : Continuous f := Extension.ordinary_continuous C.retract C.near hf C.radial
  let z : C(R.native.K,ℂ) := ⟨f,hc⟩
  have hz : z ∈ Set.range S.compact := by
    refine (S.full z).mpr ⟨?_,fun p a ↦ ?_⟩
    · rw [C.ordinary]
      exact hf
    · change S.value x (R.native.K.subtype (p.val*a)*g) =
        u.frame.native.char ψ (R.native.K.subtype.subgroupComap u.frame.native.large p) *
        S.value x (R.native.K.subtype a * g)
      rw [map_mul,mul_assoc]
      exact S.left x (R.native.K.subtype.subgroupComap u.frame.native.large p) _
  obtain ⟨y,hy⟩ := hz
  exact ⟨y,fun a ↦ congrArg (fun f : C(R.native.K,ℂ) ↦ f a) hy⟩

end CompactSeed

end Directional

end BMSZ.Theory.GoodIntegral
