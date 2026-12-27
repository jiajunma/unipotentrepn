import CombUnipotent.Cartans.RealParameterB

/-! # The real normalizer action on every coordinate and every character differential -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines Complex
open CartanB (lattice unitSign_val)
variable {t s r : ℕ} {A : Type}

def pull (q : SignedPerm (Axes t s r A)) (h : RealLines (onLines q)) :
    Diagonal t s r A →* Diagonal t s r A where
  toFun z := ⟨z.val ∘ onLines q,pullback (onLines_paired q) h.1 z.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def raw (v : Axes t s r A → ℂ) (x : LinesOf t s r A) : ℂ :=
  if x.2 then -v x.1 else v x.1

theorem tangent_iff (v : Axes t s r A → ℂ) :
    v ∈ tangent t s r A ↔ ∀ x, raw v (bar t s r A x) = conj (raw v x) := by
  constructor
  · exact fun h ↦ signed_real ⟨v,h⟩
  · intro h
    refine ⟨fun i ↦ ?_,fun k ↦ ?_,fun a ↦ ?_⟩
    · have he := h (inl (i,false),false)
      norm_num [raw,bar,onLines_apply,realAction,complexPair,compact] at he
      exact neg_eq_iff_eq_neg.mp he
    · have he := h (inr (inl k),false)
      norm_num [raw,bar,onLines_apply,realAction,complexPair,compact] at he
      exact neg_eq_iff_eq_neg.mp he
    · simpa [raw,bar,onLines_apply,realAction,complexPair,compact]
        using (h (inr (inr a),false)).symm

variable (q : SignedPerm (Axes t s r A)) (h : RealLines (onLines q))

def rawPull (v : Tangent t s r A) (i : Axes t s r A) := q.ε i * v.val (q.π i)

theorem raw_at (v : Tangent t s r A) (x : LinesOf t s r A) :
    raw (rawPull q v) x = signed v (onLines q x) := by
  rcases x with ⟨i,_|_⟩ <;> rcases q.signs i with he|he <;>
    norm_num [raw,rawPull,signed,onLines_apply,he]

def tangentPull (q : SignedPerm (Axes t s r A)) (h : RealLines (onLines q))
    (v : Tangent t s r A) : Tangent t s r A :=
  ⟨rawPull q v,(tangent_iff _).mpr fun x ↦ by
    have he : onLines q (bar t s r A x) = bar t s r A (onLines q x) :=
      DFunLike.congr_fun h.1.eq x
    rw [raw_at,raw_at,he,signed_real]⟩

theorem pull_exp (v : Tangent t s r A) :
    pull q h (exponential v) = exponential (tangentPull q h v) := by
  apply Subtype.ext
  funext x
  exact congrArg exp (raw_at q v x).symm

variable [Fintype A]

theorem pairing_pull (w : Axes t s r A → ℤ) (v : Tangent t s r A) :
    pairing w (tangentPull q h v) = pairing (lattice (Equiv.refl _) q w) v := by
  unfold pairing
  rw [← Equiv.sum_comp q.π (fun i ↦ ((lattice (Equiv.refl _) q w i : ℤ) : ℂ) / 2 * v.val i)]
  apply sum_congr rfl
  intro i _
  change _ * (q.ε i * _) = (((CartanB.unitSign q (q.π i)).val *
    w (q.π.symm (q.π i)) : ℤ) : ℂ) / 2 * _
  rw [symm_apply_apply,Int.cast_mul,unitSign_val,inv_sign]
  simp
  ring

theorem pull_differential {w : Axes t s r A → ℤ} {χ : Diagonal t s r A →* ℂ}
    (hw : Differential χ w) :
    Differential (χ.comp (pull q h)) (lattice (Equiv.refl _) q w) := by
  rw [differential_iff] at hw ⊢
  intro v
  rw [MonoidHom.comp_apply,pull_exp,hw,pairing_pull]

end BMSZ.Counting.RealTorus
