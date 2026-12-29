import CombUnipotent.AC.OrbitFiltration

/-! # An additive length gives finite filtrations into elementary or small factors
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    {D S : ModuleCat.{0} R → Prop} {X Y Z : ModuleCat.{0} R} {d e : G}


/-- Only additivity in the ambient class and the zero test are needed.
In the application one localizes at a minimal prime. -/
def openLength (D S : ModuleCat.{0} R → Prop) (l : ModuleCat.{0} R → ℕ) : Prop :=
  ∀ X : ModuleCat.{0} R, D X → (S X ↔ l X = 0) ∧
    ∀ U : Submodule R X, l X = l (ModuleCat.of R U) + l (ModuleCat.of R (X ⧸ U))

variable {l : ModuleCat.{0} R → ℕ}

theorem total_exists (hd : subquotients D) (hl : openLength D S l) (hx : D X) :
    ∃ d, total D S v X d := by
  generalize hX : l X = n
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases ht : single S X
    · exact ⟨_,.leaf hx ht⟩
    unfold single at ht
    push Not at ht
    obtain ⟨U,hu,hq⟩ := ht
    obtain ⟨a,b⟩ := hd.2 X hx U
    have h₁ := mt (hl _ a).1.mpr hu
    have h₂ := mt (hl _ b).1.mpr hq
    have hsum := (hl X hx).2 U
    obtain ⟨c,t⟩ := ih (l (ModuleCat.of R U)) (by omega) a rfl
    obtain ⟨d,u⟩ := ih (l (ModuleCat.of R (X ⧸ U))) (by omega) b rfl
    exact ⟨c+d,.join hx U t u⟩

end BMSZ.AC.Orbit
