import CombUnipotent.Theory.ClassPosition

/-! # Reading the two different determinant bits in the Howe tower -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

variable {S A : Stage} {T : Tower} {C : Charts T}
  {s : Kind} {z w : Signs} {a : T.A} {xs : DualPart} {x : ℕ}

/-- The two actions on the labels of the smooth category. In (3.16)
the second character is specified only on the maximal compact. -/
structure RowCharacters (C : Charts T) where
  det : ∀ s z, Fin 2 → CharacterOp T s z
  neg : ∀ s z, Fin 2 → CharacterOp T s z
  id_det : ∀ s z, (det s z 0).perm = Equiv.refl T.A
  id_neg : ∀ s z, (neg s z 0).perm = Equiv.refl T.A
  zero_det : ∀ s z, (det s z 0).χ = 1
  zero_neg : ∀ s z, (neg s z 0).χ = 1
  pull_det : ∀ {R : Stage} {r u} (P : Position C R r u), OrthogonalSign R →
    ∀ g, (det r u 1).χ (P.group g) = R.det g
  pull_neg : ∀ {R : Stage} {r u} (P : Position C R r u), OrthogonalSign R →
    ∀ k : R.native.K, (neg r u 1).χ (P.group k.val) = R.negativeDet k
  square : ∀ s z g, (neg s z 1).χ g * (neg s z 1).χ g = 1

namespace RowCharacters

def bit (b : Bool) : Fin 2 := if b then 1 else 0

theorem before (p : Node xs) : bit (ordinaryPaint p).before = p.pre := by
  have h (γ : RootType) (e : Fin 2) :
      bit (decide ((γ = .C ∨ γ = .M) ∧ e = 1)) =
        if oddFree (ordinary γ) then 0 else e := by
    cases γ <;> fin_cases e <;> rfl
  exact h p.t.γ p.w.epsilon

theorem after (p : Node xs) : bit (ordinaryPaint p).after = p.post := by
  have h (γ : RootType) (e : Fin 2) :
      bit (decide ((γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) ∧ e = 1)) =
        if oddFree (ordinary γ) then e else 0 := by
    cases γ <;> fin_cases e <;> rfl
  exact h p.t.γ p.t.epsilon

theorem before_orth (p : Paint (x :: xs)) (h : p.before = true) :
    p.tail.kind = .B ∨ p.tail.kind = .D := by
  rw [p.dual]
  cases p with
  | plain τ w _ _ =>
    rcases (of_decide_eq_true h).1 with he|he <;> simp [Paint.kind,he,ordinary,Kind.dual]
  | symp | orth => contradiction

theorem after_orth (p : Paint xs) (h : p.after = true) :
    p.kind = .B ∨ p.kind = .D := by
  cases p with
  | plain τ w _ _ =>
    rcases (of_decide_eq_true h).1 with he|he|he <;> simp [Paint.kind,he,ordinary]
  | symp | orth => contradiction

variable (d : RowCharacters C) {X : Smooth A} {R : Theta S X x}
  {p : Paint (x :: xs)}

theorem input (c : R.Characters p) (a : p.tail.Realizes A)
    (v : Position C A s w) (g : A.G) :
    (d.det s w (bit p.before)).χ (v.group g) = R.before.val g := by
  cases h : p.before with
  | false =>
    rw [show bit false = 0 from rfl,d.zero_det,c.before_one h]
    rfl
  | true =>
    have ho : OrthogonalSign A := by
      rw [OrthogonalSign,a.kind]
      exact before_orth p h
    exact (d.pull_det v ho g).trans (c.before_det h g).symm

theorem output (c : R.Characters p) (b : p.Realizes S)
    (u : Position C S s z) (g : S.G) :
    (d.neg s z (bit p.after)).χ (u.group g) = R.after.val g := by
  cases h : p.after with
  | false =>
    rw [show bit false = 0 from rfl,d.zero_neg,c.after_one h]
    rfl
  | true =>
    have ho : OrthogonalSign S := by
      rw [OrthogonalSign,b.kind]
      exact after_orth p h
    let χ := (d.neg s z 1).χ.comp u.group.toMonoidHom
    exact compact_quadratic (S := S) (χ := χ) (ψ := R.after.val)
      (fun k ↦ d.square s z _) R.after_sq
      (fun k ↦ (d.pull_neg u ho k).trans (c.after_det h k).symm) g

end RowCharacters

end BMSZ.Theory
