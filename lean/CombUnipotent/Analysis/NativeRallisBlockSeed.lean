import CombUnipotent.Analysis.NativeRallisBlockLocal

/-! # The compact section space and extension to the group -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional.OnBlocks

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind}
  {F : BlockRow A U R s}
  {u : F.Coordinates} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

/-- A compact model consists of a Fréchet space of smooth compact
sections, without an action of the full group. -/
structure CompactSeed (u : F.Coordinates) (ψ : u.frame.native.large →* ℂ)
    (E : Type) [AddCommGroup E] [Module ℂ E] [UniformSpace E] where
  compact : E →L[ℂ] C(R.native.K,ℂ)
  inj : Function.Injective compact
  full : FullScalar compact (u.frame.native.large.comap R.native.K.subtype)
    (Extension.restriction R.native.K.subtype (u.frame.native.char ψ))
    (Extension.smooth {d | Direction d})

/-- Restriction to the compact stabilizer removes the nonunitary
absolute value in both quaternionic cases. -/
theorem compact_reciprocal (hψ : Continuous ψ)
    (p : u.frame.native.large.comap R.native.K.subtype) :
    Extension.restriction R.native.K.subtype (u.frame.native.char (reciprocal ψ)) p =
      conj (Extension.restriction R.native.K.subtype (u.frame.native.char ψ) p) := by
  let t := R.native.K.subtype.subgroupComap u.frame.native.large p
  have h : ‖ψ t‖ = 1 :=
    Extension.on_compact u.frame.native.closed_large continuous_subtypeVal hψ p
  have e : reciprocal ψ t = conj (ψ t) := by
    apply mul_left_cancel₀ (isUnit_iff_ne_zero.mp ((Group.isUnit t).map ψ))
    change ψ t * ψ t⁻¹ = _
    rw [← map_mul,mul_inv_cancel,map_one,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
    norm_num
  change u.frame.native.char (reciprocal ψ) t = conj (u.frame.native.char ψ t)
  simp only [BlockPlane.char,induce,MonoidHom.mul_apply,e,map_mul,deltaHalf,
    MonoidHom.coe_mk,OneHom.coe_mk,Complex.conj_ofReal]

def dualSeed (S : ScalarSection u ψ L) (hψ : Continuous ψ) :
    CompactSeed u (reciprocal ψ) (opposite L).X where
  compact := conjugateMap S.compact
  inj _ _ e := S.inj (star_injective e)
  full := conjugate_full S.full (compact_reciprocal hψ)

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

end Directional.OnBlocks
end BMSZ.Theory.GoodIntegral
