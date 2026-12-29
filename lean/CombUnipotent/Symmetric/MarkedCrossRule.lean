import CombUnipotent.Symmetric.MarkedCrossAction

/-!
# The defining cross relation characterizes transport between orderings

The exponent in the tensor correction is specified by its double, without
choosing a method to divide by two. The full translation lattice is used
both on the ordinary torus and on its determinant cover.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Roots Det

variable {n p : ℕ} {G : Type} [Monoid G] {x : Marked n} {u : Bool}
  {w : Fin n → ℤ} {C : Fin n → Fin n → Prop} {a b : S n}

def Crossed (x : Marked n) (u : Bool) (C : Fin n → Fin n → Prop) (w : Fin n → ℤ)
    (a b : S n) (ξ χ ψ : (Fin n → ℤ) → (G →* ℂ)) : Prop :=
  ∀ ν, ∃ β : Fin n → ℤ,
    (∀ i, 2 * β i = x.actualWeight u C w b ν i - x.actualWeight u C w a ν i) ∧
    ψ (arrange b ν) = χ (arrange a ν) * ξ β

theorem crossed_iff (hw : Coset p w) (ξ χ ψ : (Fin n → ℤ) → (G →* ℂ)) :
    x.Crossed u C w a b ξ χ ψ ↔
      ∀ ν, ψ (arrange b ν) = χ (arrange a ν) * ξ (x.crossExponent u C w a b ν) := by
  constructor
  · intro h ν
    obtain ⟨β, hβ, he⟩ := h ν
    have hb : β = x.crossExponent u C w a b ν := by
      funext i
      have := hβ i
      have := x.exponent_spec u C w a b hw ν i
      omega
    rwa [hb] at he
  · exact fun h ν ↦ ⟨_, x.exponent_spec u C w a b hw ν, h ν⟩

theorem Ordinary.cross_iff (hw : Coset p w)
    (γ : x.Ordinary u (x.baseWeight u C w a)) (δ : x.Ordinary u (x.baseWeight u C w b)) :
    x.Crossed u C w a b (x.latticeChar u) γ.atWeight δ.atWeight ↔
      δ = γ.cross hw b := by
  rw [crossed_iff hw]
  constructor
  · intro he
    apply Ordinary.ext
    intro ν z
    obtain ⟨μ, rfl⟩ := (arrange b).surjective ν
    rw [he, γ.cross_formula hw]
  · rintro rfl
    exact γ.cross_formula hw b

theorem Genuine.cross_iff (hw : Coset p w)
    (γ : x.Genuine (x.baseWeight true C w a)) (δ : x.Genuine (x.baseWeight true C w b)) :
    x.Crossed true C w a b (fun β ↦ (x.latticeChar true β).comp (project x))
      γ.atWeight δ.atWeight ↔ δ = γ.cross hw b := by
  rw [crossed_iff hw]
  constructor
  · intro he
    apply Genuine.ext
    intro ν
    obtain ⟨μ, rfl⟩ := (arrange b).surjective ν
    rw [he, γ.cross_formula hw]
  · rintro rfl
    exact γ.cross_formula hw b

theorem Ordinary.cross_unique (hw : Coset p w) (b : S n)
    (γ : x.Ordinary u (x.baseWeight u C w a)) :
    ∃! δ : x.Ordinary u (x.baseWeight u C w b),
      x.Crossed u C w a b (x.latticeChar u) γ.atWeight δ.atWeight :=
  ⟨γ.cross hw b, (γ.cross_iff hw _).mpr rfl, fun δ ↦ (γ.cross_iff hw δ).mp⟩

theorem Genuine.cross_unique (hw : Coset p w) (b : S n)
    (γ : x.Genuine (x.baseWeight true C w a)) :
    ∃! δ : x.Genuine (x.baseWeight true C w b),
      x.Crossed true C w a b (fun β ↦ (x.latticeChar true β).comp (project x))
        γ.atWeight δ.atWeight :=
  ⟨γ.cross hw b, (γ.cross_iff hw _).mpr rfl, fun δ ↦ (γ.cross_iff hw δ).mp⟩

end BMSZ.Counting.Symmetric.Marked
