import CombUnipotent.Cartans.RealParameterSpFamilies

/-! # Positive grading coordinates in the original symplectic space -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

open RealMatrix Regular Standard FormData Lines Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)}
  (p : Standard.Position C H (Chart.realSympl t k A))
local notation "B" => Chart.realSympl t k A

def active : Axis t k A → LinesOf t k 0 A
  | inl (i,u) => (inl (i,false),u)
  | inr a => (inr a,false)

def onPositive : C.S.eigenspace 1 →ₗ[ℂ] (Axis t k A → ℂ) where
  toFun x i := p.P.map x.val (active i)
  map_add' x y := by ext i : 1; simp
  map_smul' z x := by ext i : 1; simp

theorem active_L (x : C.S.eigenspace 1) :
    (B).data.L (p.P.map x.val) = Complex.I • p.P.map x.val := by
  have hx := mem_eigenspace_iff.mp x.property
  have hd : C.d = -1 := p.hd
  rw [one_smul,ClassicalSpace.S_apply,hd,ClassicalSpace.phase,
    ite_eq_right (by norm_num)] at hx
  have he : C.L x.val = Complex.I • x.val := by
    exact (inv_smul_eq_iff₀ Complex.I_ne_zero).mp hx
  change (B).space.L _ = _
  rw [← p.P.L,he,map_smul]

theorem active_other (x : C.S.eigenspace 1) (i : LinesOf t k 0 A)
    (hi : p.P.map x.val i = 0) :
    p.P.map x.val ((B).data.pair ((B).data.bar i)) = 0 := by
  have h := congrFun (active_L p x) ((B).data.pair ((B).data.bar i))
  rw [(B).data.L_pair,hi,mul_zero,Pi.smul_apply,smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero

theorem active_last (x : C.S.eigenspace 1) (j : Fin k) :
    p.P.map x.val (compactAxis j,true) = 0 := by
  let i : LinesOf t k 0 A := (compactAxis j,true)
  have hi : (B).data.pair ((B).data.bar i) = i := by
    change Paired.swap _ (Lines.bar t k 0 A (compactAxis j,true)) = _
    norm_num [Lines.bar,onLines_apply,realAction,Lines.compact,compactAxis,i]
  have h := congrFun (active_L p x) ((B).data.pair ((B).data.bar i))
  rw [(B).data.L_pair,hi,Pi.smul_apply,smul_eq_mul] at h
  have he : (B).data.ε * (B).data.d * (B).data.j ((B).data.pair i) * (B).data.k i =
      -Complex.I := by
    norm_num [Chart.data,Chart.realSympl,Signs.sp,Signs.model,Signs.k,Signs.j,Signs.phase,
      i,compactAxis]
  rw [he,neg_mul] at h
  exact (mul_eq_zero.mp (neg_eq_self.mp h)).resolve_left Complex.I_ne_zero

end BMSZ.Counting.CartanSp.Meta
