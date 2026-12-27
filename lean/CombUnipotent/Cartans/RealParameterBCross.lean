import CombUnipotent.Cartans.RealParameterBShift

/-! # The cross action on all real characters in type B, equation (4.5) -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t s r : ℕ} {A B G : Type} [Fintype A] {e : B ⊕ G ≃ Axis t s r A}
  {d : ChoiceOfRoots t s r A}

/-- Twice the differential at the weight ν₀+ν. -/
def differentialAt (x : Parameter e d) (ν : B ⊕ G → ℤ) :=
  baseWeight e d x.chart + twice (lattice e x.chart ν)

/-- Formula (4.5) on the actual matrix torus. The tensor factor is
determined by the difference of the two differentials. -/
def Cross (u : IntegralWeyl B G) (x y : Parameter e d) : Prop :=
  y.chart = x.chart * (block e u)⁻¹ ∧
    ∀ ν, ∃ β, differentialAt y ν - differentialAt x ν = twice β ∧
      y.family.atWeight ν = x.family.atWeight ν * algebraic β

theorem Cross.unique {u : IntegralWeyl B G} {x y z : Parameter e d}
    (h : Cross u x y) (k : Cross u x z) : y = z := by
  have he := h.1.trans k.1.symm
  apply (identify e d).injective
  refine LocalParameter.ext he ?_
  obtain ⟨b,hb,hc⟩ := h.2 0
  obtain ⟨b',hb',hc'⟩ := k.2 0
  have hd : differentialAt y 0 = differentialAt z 0 := by
    unfold differentialAt
    rw [he]
  rw [hd,hb'] at hb
  have hp : b' = b := by
    funext i
    have hi : 2 * b' i = 2 * b i := congrFun hb i
    omega
  subst b'
  change y.family.split = z.family.split
  rw [Gamma.split,Gamma.split,hc,hc']

theorem split_cross (d : ChoiceOfRoots t s r A) (u : IntegralWeyl B G) (v : Frame e)
    (x : A → ℤˣ) :
    (realize e d (u • v)).family.split x =
      (realize e d v).family.split x * ∏ i, ((x i).val : ℂ) ^ shift d v u (Frame.axis i) := by
  rw [realize_split,realize_split,v.formula_4_5]
  simp only [split_shift]

theorem cross_realize (d : ChoiceOfRoots t s r A) (u : IntegralWeyl B G) (v : Frame e) :
    Cross u (realize e d v) (realize e d (u • v)) := by
  let x := realize e d v
  let y := realize e d (u • v)
  let β := shift d v u
  have h : baseWeight e d y.chart = baseWeight e d x.chart + twice β := shift_eq d v u
  refine ⟨rfl,fun ν ↦ ?_⟩
  exact ⟨displacement (lattice e x.chart) (lattice e y.chart) β ν,displacement_eq h ν,
    Gamma.twist x.family y.family β h (split_cross d u v) ν⟩

instance : MulAction (IntegralWeyl B G) (Parameter e d) where
  smul u x := realize e d (u • (realize e d).symm x)
  one_smul x := by
    change realize e d ((1 : IntegralWeyl B G) • (realize e d).symm x) = _
    rw [one_smul,apply_symm_apply]
  mul_smul u w x := by
    change realize e d ((u*w) • (realize e d).symm x) =
      realize e d (u • (realize e d).symm (realize e d (w • (realize e d).symm x)))
    rw [symm_apply_apply,mul_smul]

theorem realize_cross (d : ChoiceOfRoots t s r A) (u : IntegralWeyl B G) (v : Frame e) :
    u • realize e d v = realize e d (u • v) := by
  change realize e d (u • (realize e d).symm _) = _
  rw [symm_apply_apply]

theorem cross_iff (u : IntegralWeyl B G) (x y : Parameter e d) :
    Cross u x y ↔ y = u • x := by
  obtain ⟨v,rfl⟩ := (realize e d).surjective x
  rw [realize_cross]
  exact ⟨fun h ↦ h.unique (cross_realize d u v),fun h ↦ h.symm ▸ cross_realize d u v⟩

end BMSZ.Counting.CartanB.Langlands
