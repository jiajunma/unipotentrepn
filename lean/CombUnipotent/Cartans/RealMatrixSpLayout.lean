import CombUnipotent.Cartans.RealMatrixSpOrientation

/-! # A standard indexing of all simple weight spaces -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open Regular Standard Sum
variable {C : ClassicalSpace V}
namespace Element
variable (R : Element C)

open Lines Change

def signs : Signs := ⟨C.ε,C.d,C.ε_sq,C.d_sq⟩

structure Layout where
  t : ℕ
  s : ℕ
  r : ℕ
  a : ℕ
  single : C.d = -1 → r = 0
  real : Fin a → C.ε*C.d = 1
  axes : LinesOf t s r (Fin a) ≃ R.Weight
  pair : ∀ x, axes (Paired.swap _ x) = R.partner (axes x)
  bar : ∀ x, axes (Lines.bar t s r (Fin a) x) = R.bar (axes x)
  compact : ∀ p, R.hasPhase (axes (inr (inl p),false)) ((signs (C := C)).phase p)

def layout (h : Even (finrank ℂ V)) : R.Layout := by
  letI := R.order
  let P := Change.parts R.orbitIndex
  have hc (p : Fin P.s ⊕ Fin P.r) :
      R.color (P.baseLine (inr (inl p))) = if p.isRight then 1 else -1 := by
    rw [← R.orbit_color]; exact P.sign p
  refine ⟨P.t,P.s,P.r,P.a,?_,?_,P.bijection (R.paired h),P.index_partner,P.index_real,?_⟩
  · intro hd
    by_contra hr
    have hh := hc (inr ⟨0,Nat.pos_of_ne_zero hr⟩)
    norm_num [color,hd] at hh
  · intro u
    let i := P.baseLine (inr (inr u))
    exact R.real_requires_involution (R.adapted_eigen i) ((R.real_weight i).mp (P.split u))
  · intro p
    let i := P.baseLine (inr (inl p))
    have hi : i.val.re = 0 := (R.compact_weight i).mp (P.plane_real p)
    change R.hasPhase i (if C.d = 1 then (if p.isRight then 1 else -1) else Complex.I)
    rcases mul_self_eq_one_iff.mp C.d_sq with hd|hd
    · rw [ite_eq_left hd,← hc]
      exact R.color_phase hd i hi
    · rw [ite_eq_right (by norm_num [hd])]
      have hl : i ≤ R.partner i := by
        have he : Change.least R.orbitIndex i = i := P.least_base _
        exact le_trans he.ge (show Change.least R.orbitIndex i ≤ R.partner i from
          le_trans (min_le_left _ _) (min_le_right _ _))
      exact R.forward hd i hi (Prod.Lex.monotone_fst (R.key i) (R.key (R.partner i)) hl)

end Element

end BMSZ.Counting.RealMatrix.Regular
