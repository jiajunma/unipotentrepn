import CombUnipotent.Symmetric.MarkedCrossAction
import CombUnipotent.Symmetric.MarkedReadFamily

/-! # The marked involution of a numbered parameter in abstract coordinates -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Roots

variable {n p : ℕ} {x : Marked n} {w : Fin n → ℤ} {a : S n}
  {C : Fin n → Fin n → Prop}

theorem Ordinary.cross_marking (hw : Coset p w) (b : S n)
    (γ : x.Ordinary false (x.baseWeight false C w a)) :
    (γ.cross hw b).marking (arrange b (centralIndex w)) =
      γ.marking (arrange a (centralIndex w)) := by
  refine Marked.ext rfl ?_
  funext i
  by_cases hi : x.partner i = i
  · simp [marking, hi, γ.cross_sign hw b i hi]
  · simp [marking, hi]

theorem arrange_coset (a : S n) (hw : Coset p w) : Coset p (arrange a w) :=
  fun i ↦ hw (a i)

def linearLabels (x : Marked n) (C : Fin n → Fin n → Prop) (hw : Coset p w) (a : S n) :
    x.Ordinary false (x.baseWeight false C w a) ≃ {y : Marked n // y.partner = x.partner} :=
  Ordinary.markings (arrange a (centralIndex w)) (x.linear_test a C _ (arrange_coset a hw))

theorem linearLabels_apply (hw : Coset p w) (γ : x.Ordinary false (x.baseWeight false C w a)) :
    (x.linearLabels C hw a γ).val = γ.marking (arrange a (centralIndex w)) := rfl

def linearTag (x : Marked n) (C : Fin n → Fin n → Prop) (w : Fin n → ℤ)
    (γ : x.Numbered false C w) : Marked n :=
  γ.1 • γ.2.marking (arrange γ.1 (centralIndex w))

theorem linear_equivariant (hw : Coset p w) (g : S n) (γ : x.Numbered false C w) :
    let := x.ordinaryAction false C hw
    x.linearTag C w (g • γ) = g • x.linearTag C w γ := by
  let := x.ordinaryAction false C hw
  change (g * γ.1) • (γ.2.cross hw (g * γ.1)).marking (arrange (g * γ.1) (centralIndex w)) = _
  rw [γ.2.cross_marking hw, mul_smul]
  rfl

theorem unitary_equivariant (hw : Coset p w) (g : S n) (γ : x.Numbered true C w) :
    let := x.ordinaryAction true C hw
    (g • γ).1 • x = g • (γ.1 • x) :=
  mul_smul g γ.1 x

theorem covered_equivariant (hw : Coset p w) (g : S n) (γ : x.Covered C w) :
    let := x.coveredAction C hw
    (g • γ).1 • x = g • (γ.1 • x) :=
  mul_smul g γ.1 x

theorem perfect_marking (hp : x.perfect) (γ : x.Ordinary false w) (β : Fin n → ℤ) :
    γ.marking β = x := by
  refine Marked.ext rfl ?_
  funext i
  have hn : x.plus i ≠ true := fun h ↦ hp i (x.single i h)
  simp [Ordinary.marking, hp i, hn]

theorem quaternionic_tag (hp : x.perfect) (γ : x.Numbered false C w) :
    x.linearTag C w γ = γ.1 • x := by
  rw [linearTag, perfect_marking hp]

end BMSZ.Counting.Symmetric.Marked
