import CombUnipotent.Cartans.RealParameterDShift

/-! # The cross action on type D families in equation (4.5) -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
open CartanB.Langlands (Axis N)
open CartanB (unitSign Directions lattice Split Frame)
variable {t s r n : ℕ} {A B G : Type} [Fintype A]
  {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

/-- Twice the differential at the weight ν₀+ν. -/
def differentialAt (x : Parameter e o) (ν : B ⊕ G → ℤ) :=
  base e o x.chart + twice (ξ e x.chart ν)

/-- Formula (4.5) on the actual matrix torus. The tensor factor is
determined by the difference of the two differentials. -/
def Cross (u : CartanSp.Cross B G) (x y : Parameter e o) : Prop :=
  y.chart = x.chart * (block e u)⁻¹ ∧
    ∀ ν, ∃ β, differentialAt y ν - differentialAt x ν = twice β ∧
      y.family.atWeight ν = x.family.atWeight ν * algebraic β

theorem Cross.unique {u : CartanSp.Cross B G} {x y z : Parameter e o}
    (h : Cross u x y) (k : Cross u x z) : y = z := by
  have he := h.1.trans k.1.symm
  apply (identify e o).injective
  refine CartanSp.Parameter.ext he ?_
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

theorem split_cross (o : Axis t s r A ≃ Fin n) (u : CartanSp.Cross B G) (v : Packet s r e)
    (x : A → ℤˣ) :
    (realize e o (u • v)).family.split x =
      (realize e o v).family.split x * ∏ i, ((x i).val : ℂ) ^ shift o v u (Frame.axis i) := by
  rw [realize_split,realize_split]
  change Split.character (u • v.raw).actual x = _
  rw [v.raw.formula_4_5]
  simp only [split_shift]

theorem cross_realize (o : Axis t s r A ≃ Fin n) (u : CartanSp.Cross B G) (v : Packet s r e) :
    Cross u (realize e o v) (realize e o (u • v)) := by
  let x := realize e o v
  let y := realize e o (u • v)
  let β := shift o v u
  have h : base e o y.chart = base e o x.chart + twice β := shift_eq o v u
  refine ⟨rfl,fun ν ↦ ?_⟩
  exact ⟨displacement (ξ e x.chart) (ξ e y.chart) β ν,displacement_eq h ν,
    Gamma.twist x.family y.family β h (split_cross o u v) ν⟩

instance : MulAction (CartanSp.Cross B G) (Parameter e o) where
  smul u x := realize e o (u • (realize e o).symm x)
  one_smul x := by
    change realize e o ((1 : CartanSp.Cross B G) • (realize e o).symm x) = _
    rw [one_smul,apply_symm_apply]
  mul_smul u w x := by
    change realize e o ((u*w) • (realize e o).symm x) =
      realize e o (u • (realize e o).symm (realize e o (w • (realize e o).symm x)))
    rw [symm_apply_apply,mul_smul]

theorem realize_cross (o : Axis t s r A ≃ Fin n) (u : CartanSp.Cross B G) (v : Packet s r e) :
    u • realize e o v = realize e o (u • v) := by
  change realize e o (u • (realize e o).symm _) = _
  rw [symm_apply_apply]

theorem cross_iff (u : CartanSp.Cross B G) (x y : Parameter e o) :
    Cross u x y ↔ y = u • x := by
  obtain ⟨v,rfl⟩ := (realize e o).surjective x
  rw [realize_cross]
  exact ⟨fun h ↦ h.unique (cross_realize o u v),fun h ↦ h.symm ▸ cross_realize o u v⟩

end BMSZ.Counting.CartanD.Langlands
