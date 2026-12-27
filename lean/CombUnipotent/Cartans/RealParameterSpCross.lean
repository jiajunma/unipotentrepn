import CombUnipotent.Cartans.RealParameterSpShift

/-! # Equation (4.5) for all genuine and ordinary characters on the covering torus -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB Sum RealTorus
variable {t k : ℕ} {A B G : Type}
variable [Fintype A] {m : Bool} {e : B ⊕ G ≃ Axis t k A} {d : Roots t k A}

@[ext] theorem Param.ext {x y : Param m e d} (he : x.chart = y.chart)
    (h : x.family.atWeight 0 = y.family.atWeight 0) : x = y := by
  obtain ⟨q,f⟩ := x
  obtain ⟨r,g⟩ := y
  change q = r at he
  subst r
  exact congrArg (Param.mk q) (Meta.Family.ext h)

/-- Twice the differential at the weight ν₀+ν. -/
def differentialAt (x : Param m e d) (ν : B ⊕ G → ℤ) :=
  baseWeight m e d x.chart + twice (lattice e x.chart ν)

/-- Formula (4.5) on the actual matrix torus. The tensor factor is
determined by the difference of the two differentials. -/
def Cross (u : CartanSp.Cross B G) (x y : Param m e d) : Prop :=
  y.chart = x.chart * (block e u)⁻¹ ∧
    ∀ ν, ∃ β, differentialAt y ν - differentialAt x ν = twice β ∧
      y.family.atWeight ν = x.family.atWeight ν * (algebraic β).comp (Meta.project t k A)

theorem Cross.unique {u : CartanSp.Cross B G} {x y z : Param m e d}
    (h : Cross u x y) (k : Cross u x z) : y = z := by
  have he := h.1.trans k.1.symm
  refine Param.ext he ?_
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
  rw [hc,hc']

theorem split_cross (d : Roots t k A) (u : CartanSp.Cross B G) (v : ParameterFrame m e)
    (x : A → ℤˣ) :
    (realize m e d (u • v)).family.ordinary.split x =
      (realize m e d v).family.ordinary.split x * ∏ i, ((x i).val : ℂ) ^ shift d v u (Frame.axis i) := by
  rw [realize_split,realize_split,v.formula_4_5]
  simp only [split_shift]

theorem cross_realize (d : Roots t k A) (u : CartanSp.Cross B G) (v : ParameterFrame m e) :
    Cross u (realize m e d v) (realize m e d (u • v)) := by
  let x := realize m e d v
  let y := realize m e d (u • v)
  let β := shift d v u
  have h : baseWeight m e d y.chart = baseWeight m e d x.chart + twice β := shift_eq d v u
  refine ⟨rfl,fun ν ↦ ?_⟩
  refine ⟨displacement (lattice e x.chart) (lattice e y.chart) β ν,displacement_eq h ν,
    ?_⟩
  have h' : baseWeight m e d y.chart - Meta.correction m =
      baseWeight m e d x.chart - Meta.correction m + twice β := by
    rw [h,add_sub_right_comm]
  rw [x.family.actual,y.family.actual,Gamma.twist x.family.ordinary y.family.ordinary β h'
    (split_cross d u v) ν,Meta.extend_translate]

instance : MulAction (CartanSp.Cross B G) (Param m e d) where
  smul u x := realize m e d (u • (realize m e d).symm x)
  one_smul x := by
    change realize m e d ((1 : CartanSp.Cross B G) • (realize m e d).symm x) = _
    rw [one_smul,apply_symm_apply]
  mul_smul u w x := by
    change realize m e d ((u*w) • (realize m e d).symm x) =
      realize m e d (u • (realize m e d).symm (realize m e d (w • (realize m e d).symm x)))
    rw [symm_apply_apply,mul_smul]

theorem realize_cross (d : Roots t k A) (u : CartanSp.Cross B G) (v : ParameterFrame m e) :
    u • realize m e d v = realize m e d (u • v) := by
  change realize m e d (u • (realize m e d).symm _) = _
  rw [symm_apply_apply]

theorem cross_iff (u : CartanSp.Cross B G) (x y : Param m e d) :
    Cross u x y ↔ y = u • x := by
  obtain ⟨v,rfl⟩ := (realize m e d).surjective x
  rw [realize_cross]
  exact ⟨fun h ↦ h.unique (cross_realize d u v),fun h ↦ h.symm ▸ cross_realize d u v⟩

end BMSZ.Counting.CartanSp.Langlands
