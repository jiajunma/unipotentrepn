import CombUnipotent.Orbit.GraphExtension
import CombUnipotent.Orbit.RowModel

/-! # Isomorphism classes of real forms with a Cartan operator, Construction §4.1 -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Analysis

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {s : Kind}

/-- Simultaneous isomorphism of the bilinear form and the two operators. -/
structure CartanIso (C : ClassicalSpace V) (D : ClassicalSpace W) (e : V ≃ₗ[ℂ] W) : Prop
    extends Preserves C D e where
  cartan : ∀ x, D.L (e x) = e (C.L x)

theorem CartanIso.compact {e : V ≃ₗ[ℂ] V} (h : CartanIso C C e) : e ∈ C.compactGroup :=
  ⟨h.toPreserves.group,h.cartan⟩

theorem CartanIso.metric {e : V ≃ₗ[ℂ] W} (h : CartanIso C D e) (x y : V) :
    D.h (e x) (e y) = C.h x y := by
  rw [ClassicalSpace.h,ClassicalSpace.h,h.cartan,h.real,h.form]

theorem RowType.eq_dot (hs : RowType C s 0) :
    C.d = if oddFree s then 1 else -1 := by simpa only [pow_zero,mul_one] using hs.dot

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

namespace FormGraph

theorem extend {R : Submodule ℂ (V × W)} (h : FormGraph C D R)
    (hz : C.gradingSignature = D.gradingSignature) :
    ∃ e : V ≃ₗ[ℂ] W, CartanIso C D e ∧ ∀ p ∈ R, e p.1 = p.2 := by
  obtain ⟨T,hr,ht,hd⟩ := h.full hz
  have hd' : finrank ℂ T = finrank ℂ W := by
    rw [hd,← C.gradingSignature_sum,hz,D.gradingSignature_sum]
  let l := LinearEquiv.ofBijective (left T) ⟨ht.fst_inj,
    (injective_iff_surjective_of_finrank_eq_finrank hd).mp ht.fst_inj⟩
  let r := LinearEquiv.ofBijective (right T) ⟨ht.snd_inj,
    (injective_iff_surjective_of_finrank_eq_finrank hd').mp ht.snd_inj⟩
  let e := l.symm.trans r
  have he (p : V × W) (hp : p ∈ T) : e p.1 = p.2 := by
    change e (l ⟨p,hp⟩) = r ⟨p,hp⟩
    rw [show e = l.symm.trans r from rfl,LinearEquiv.trans_apply,l.symm_apply_apply]
  have hm (x : V) : (x,e x) ∈ T := by
    obtain ⟨p,rfl⟩ := l.surjective x
    change (p.val.1,e p.val.1) ∈ T
    rw [he _ p.prop]; exact p.prop
  exact ⟨e,⟨⟨h.eps,h.dot,fun x y ↦ (ht.form (hm x) (hm y)).symm,
    fun x ↦ (he _ (ht.real _ (hm x))).symm⟩,
    fun x ↦ (he _ (ht.cartan _ (hm x))).symm⟩,fun p hp ↦ he _ (hr hp)⟩

end FormGraph

/-- The ordered signature is a complete invariant for fixed signs.
This also proves that changing L does not change its conjugacy class. -/
theorem cartan_classification (he : C.ε = D.ε) (hd : C.d = D.d) :
    (∃ e : V ≃ₗ[ℂ] W, CartanIso C D e) ↔ C.gradingSignature = D.gradingSignature := by
  constructor
  · rintro ⟨e,h⟩; exact h.toPreserves.signature
  · intro hz
    obtain ⟨e,h,_⟩ := (FormGraph.origin he hd).extend hz
    exact ⟨e,h⟩

theorem RowType.allowed (hs : RowType C s 0) : RowOK s C.gradingSignature := by
  rw [RowOK]
  split
  · next h =>
    intro hq
    have hd : C.d = 1 := hs.eq_dot.trans (ite_eq_left h)
    have he := hs.square
    rw [hd,mul_one,ite_eq_left hq] at he
    obtain ⟨ha,hb⟩ := C.gradingSignature_even he hd
    exact ⟨Nat.even_iff.mp ha,Nat.even_iff.mp hb⟩
  · next h => exact C.gradingSignature_eq_of_d_neg (hs.eq_dot.trans (ite_eq_right h))

/-- The actual four matrix models with the indicated real and Cartan operators. -/
theorem RowType.standard (hs : RowType C s 0) :
    let Y := RowModel.model s C.gradingSignature
    ∃ e : V ≃ₗ[ℂ] Y.V, CartanIso C Y.space e := by
  have ht := RowModel.type s C.gradingSignature
  exact (cartan_classification (hs.sign.trans ht.sign.symm)
    (hs.eq_dot.trans ht.eq_dot.symm)).mpr (RowModel.signature hs.allowed).symm

theorem cartan_conjugate {D : ClassicalSpace V}
    (hε : C.ε = D.ε) (hd : C.d = D.d) (hb : C.B = D.B) (hj : C.J = D.J) :
    ∃ e ∈ C.realGroup, ∀ x, D.L (e x) = e (C.L x) := by
  have hz := C.gradingSignature_eq_of_B_J D hd.symm hb.symm hj.symm
  obtain ⟨e,h⟩ := (cartan_classification hε hd).mpr hz
  exact ⟨e,⟨fun x y ↦ by rw (occs := .pos [1]) [hb]; exact h.form x y,
    fun x ↦ by rw (occs := .pos [1]) [hj]; exact h.real x⟩,h.cartan⟩

end BMSZ.Orbit
