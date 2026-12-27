import CombUnipotent.Theory.SplitCartan
import CombUnipotent.Theory.GLPrincipalCharacter

/-! # The signed Weyl action on the actual real split Cartan -/

noncomputable section

namespace BMSZ.Theory.SplitVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical

/-- The coordinates of the real split Cartan after removing the
common genuine character when present. -/
abbrev Torus (n : ℕ) := Fin n → ℝˣ

abbrev Character (n : ℕ) := Torus n →* ℂ

variable {s : Kind} {n : ℕ} {x y : Param (Fin n)}

/-- Contravariant coordinates on the group. A sign change means
inversion on the corresponding multiplicative coordinate. -/
def pull (g : SignedPerm (Fin n)) : Torus n →* Torus n where
  toFun a i := if g.ε i = 1 then a (g.π i) else (a (g.π i))⁻¹
  map_one' := by ext i; simp
  map_mul' a b := by
    funext i
    rw [Pi.mul_apply,Pi.mul_apply]
    split <;> simp [mul_comm]

theorem pull_apply (g : SignedPerm (Fin n)) (a : Torus n) (i : Fin n) :
    pull g a i = if g.ε i = 1 then a (g.π i) else (a (g.π i))⁻¹ := rfl

theorem pull_continuous (g : SignedPerm (Fin n)) : Continuous (pull g) := by
  apply continuous_pi
  intro i
  simp only [pull_apply]
  split
  · exact continuous_apply _
  exact (continuous_apply _).inv

theorem pull_one (a : Torus n) : pull 1 a = a := by
  funext i
  simp [pull_apply]

theorem pull_mul (g h : SignedPerm (Fin n)) (a : Torus n) : pull (g*h) a = pull h (pull g a) := by
  funext i
  rcases g.signs (h.π i) with hg|hg <;> rcases h.signs i with hh|hh <;>
    norm_num [pull_apply,hg,hh]

/-- Conjugacy of the actual characters in the specified real Weyl group. -/
def relation (s : Kind) (n : ℕ) : Setoid (Character n) where
  r χ ψ := ∃ g ∈ splitWeyl s n, ψ = χ.comp (pull g)
  iseqv := by
    constructor
    · intro χ
      exact ⟨1,(splitWeyl s n).one_mem,MonoidHom.ext fun a ↦ by simp [pull_one]⟩
    · rintro χ _ ⟨g,hg,rfl⟩
      refine ⟨g⁻¹,(splitWeyl s n).inv_mem hg,MonoidHom.ext fun a ↦ ?_⟩
      simp only [MonoidHom.comp_apply,← pull_mul,inv_mul_cancel,pull_one]
    · rintro χ _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
      refine ⟨h*g,(splitWeyl s n).mul_mem hh hg,MonoidHom.ext fun a ↦ ?_⟩
      simp only [MonoidHom.comp_apply,pull_mul]

end BMSZ.Theory.SplitVogan
