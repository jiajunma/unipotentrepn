import CombUnipotent.Orbit.PrimitiveRows
import CombUnipotent.Orbit.InertiaParity

/-! # The six row-type rules in Definition 9.1 from the action of J -/

noncomputable section

namespace BMSZ.Orbit

open Module LinearMap ClassicalSpace SYD Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {X : Module.End ℂ V} {n : ℕ} {s : Kind}

/-- The type signs of the primitive multiplicity space at degree n.
Ranks of orthogonal groups and choices of covers play no role here. -/
structure RowType (C : ClassicalSpace V) (s : Kind) (n : ℕ) : Prop where
  dot : C.d * (-1)^n = if oddFree s then 1 else -1
  square : C.ε * C.d = if quaternionic s then -1 else 1

theorem RowType.next (h : RowType C s n) : RowType C s.dual (n+1) := by
  constructor
  · rw [pow_succ,← mul_assoc,h.dot,oddFree_dual]
    cases oddFree s <;> simp
  · rw [quaternionic_dual,h.square]

theorem RowType.sign (h : RowType C s 0) : C.ε = if orthogonal s then 1 else -1 := by
  have he : C.ε = C.ε * C.d * (C.d * (-1)^0) := by
    rw [pow_zero,mul_one,mul_assoc,C.d_sq,mul_one]
  rw [he,h.dot,h.square]
  cases s <;> norm_num [orthogonal,oddFree,quaternionic]

namespace RealElement
variable (h : RealElement C X)

theorem form_J (n : ℕ) (x y : V) : (h.form n).B (C.J x) (C.J y) =
    C.d * (-1)^n * conj ((h.form n).B x y) := by
  rw [form_apply,form_apply,primitive,primitive,h.J_pow,C.B_J,map_mul,← mul_assoc,
    mul_comm (C.d * (-1)^n),primitiveFactor_conj]

include h
theorem stable_ker (n : ℕ) : Hermitian.Stable C.J (ker (X^n)) :=
  fun _ hx ↦ (h.J_mem_ker n _).mpr hx

theorem alternating (he : C.ε * (-1)^n = -1) (x y : V) :
    C.B ((X^n) x) y = -C.B ((X^n) y) x := by
  rw [skew_pow h.skew,C.B_swap ((X^n) y) x,← mul_assoc,mul_comm _ C.ε,he,neg_one_mul]

variable [FiniteDimensional ℂ V]

theorem balanced (hd : C.d * (-1)^n = -1) : (h.pair n).1 = (h.pair n).2 := by
  apply Hermitian.exchange (h.stable_ker _)
  intro x
  rw [Hermitian.val,h.form_J,hd,neg_one_mul,Complex.neg_re,Complex.conj_re]
  rfl

theorem even_index (hd : C.d * (-1)^n = 1) (hj : C.ε * C.d = -1) (δ : ℝ) :
    (h.form n).index δ (ker (X^(n+1))) % 2 = 0 := by
  have he : C.ε * (-1)^n = -1 := by
    calc
      _ = C.ε * C.d * (C.d * (-1)^n) := by
        rw [← mul_assoc _ C.d, mul_assoc C.ε,C.d_sq,mul_one]
      _ = -1 := by rw [hd,hj,mul_one]
  have hsq (v : V) : C.J (C.J v) = -v := by rw [C.J_sq,hj,neg_one_smul]
  have hjj (x y : V) : (h.form n).B (C.J x) (C.J y) = conj ((h.form n).B x y) := by
    rw [h.form_J,hd,one_mul]
  have horth (x : V) : (h.form n).B x (C.J x) = 0 := by
    have hh : C.B ((X^n) x) x = 0 := neg_eq_self.mp (h.alternating he x x).symm
    rw [form_apply,primitive,hsq,map_neg,hh,neg_zero,mul_zero]
  obtain ⟨P,_,hp,hjp,heq⟩ := Hermitian.stable_index δ (h.stable_ker _) hsq hjj horth
  let Z : LinearMap.BilinForm ℂ V := LinearMap.comp C.B (X^n)
  have hz : (Z.restrict P).Nondegenerate := by
    apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro x hx
    have he' : C.B ((X^n) x.val) (C.J x.val) = 0 := hx ⟨_,hjp x x.property⟩
    apply Subtype.ext
    apply hp.ne x.property
    rw [form_apply,primitive,he',mul_zero]
  rw [← heq]
  exact skew_even hz (fun x y ↦ h.alternating he x y)

theorem row_ok (hs : RowType C s n) : RowOK s (h.pair n) := by
  have hd := hs.dot
  unfold RowOK
  split
  · rename_i ho
    intro hq
    have hj := hs.square
    rw [ite_eq_left ho] at hd
    rw [ite_eq_left hq] at hj
    exact ⟨h.even_index hd hj 1,h.even_index hd hj (-1)⟩
  · rename_i ho
    exact h.balanced (by rwa [ite_eq_right ho] at hd)

theorem readFrom_typed (hs : RowType C s n) (l : ℕ) : Typed s (h.readFrom n l) := by
  induction l generalizing n s with
  | zero => trivial
  | succ l ih =>
    rw [readFrom]
    exact ⟨h.row_ok hs,ih hs.next⟩

theorem read_typed (hs : RowType C s 0) (l : ℕ) : Typed s (h.read l) :=
  h.readFrom_typed hs l

/-- Direct calculation of all the properties of the signed diagram
from a real nilpotent map with a given nilpotence bound. -/
theorem diagram_spec (hs : RowType C s 0) {l : ℕ} (he : X^l = 0) :
    Typed s (h.read l) ∧ HasColumns X (cols (h.read l)) ∧
    sig (h.read l) = C.gradingSignature ∧ HasRows C X (h.read l) :=
  ⟨h.read_typed hs l,h.read_columns he,h.read_signature he,h.read_inertia he⟩

end RealElement
end BMSZ.Orbit
