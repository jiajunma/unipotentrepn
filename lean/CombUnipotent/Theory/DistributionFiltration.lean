import CombUnipotent.Theory.DistributionExpansion

/-! # Characters and integral multiplicities of actual smooth filtrations -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open UnitaryLift (ShortExact)
namespace CharacterSpace

variable {G M I J : Type} [Group G] [Group M] {X : CharacterSpace G}
    {Y : CharacterSpace M} {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
    {π : I → Action G} {σ : J → Action M} {w v : I →₀ ℕ} {A : Action G}

/-- Filtration by actual closed embeddings with open quotient maps.
The representatives need not be inequivalent or simple for additivity. -/
inductive Filtration (X : CharacterSpace G) (π : I → Action G) :
    Action G → (I →₀ ℕ) → Prop
  | zero {U : Action G} (member : U ∈ X.cw) (empty : Subsingleton U.V) :
      Filtration X π U 0
  | step {U V : Action G} {m : I →₀ ℕ} (i : I)
      (prev : Filtration X π U m) (member : V ∈ X.cw) (factor : π i ∈ X.cw)
      (seq : ShortExact U V (π i)) : Filtration X π V (m + Finsupp.single i 1)

def complexify (w : I →₀ ℕ) : I →₀ ℂ :=
  w.mapRange (fun n : ℕ ↦ (n : ℂ)) (by simp)

theorem complexify_apply (i : I) : complexify w i = (w i : ℂ) := rfl

def record (X : CharacterSpace G) (π : I → Action G) :
    (I →₀ ℂ) →ₗ[ℂ] (X.test →ₗ[ℂ] ℂ) :=
  Finsupp.linearCombination ℂ (X.trace ∘ π)

theorem record_single (i : I) :
    X.record π (Finsupp.single i 1) = X.trace (π i) := by simp [record]

theorem complexify_succ (i : I) :
    complexify (w + Finsupp.single i 1) = complexify w + Finsupp.single i 1 := by
  ext j
  by_cases h : i = j <;> simp [complexify_apply,h]

namespace Filtration

omit hCharacterIndependent hCharacterAdditive in
theorem member (u : X.Filtration π A w) : A ∈ X.cw := by
  cases u with
  | zero h _ => exact h
  | step _ _ h _ _ => exact h

omit hCharacterIndependent in
theorem character (hx : X ∈ D.characters G) (u : X.Filtration π A w) :
    X.trace A = X.record π (complexify w) := by
  have add := hCharacterAdditive.out X hx
  induction u with
  | zero h e =>
    rw [add.1 _ h e]
    simp [complexify]
  | step i u h f t ih =>
    rw [add.2 _ u.member _ h _ f t,ih,complexify_succ,map_add,record_single]

theorem unique {b : X.Block I} (hx : X ∈ D.characters G)
    (u : X.Filtration b.π A w) (t : X.Filtration b.π A v) : w = v := by
  have c := b.injective hx (a₁ := complexify w) (a₂ := complexify v)
    ((u.character hx).symm.trans (t.character hx))
  ext i
  exact_mod_cast (show (w i : ℂ) = v i from DFunLike.congr_fun c i)

end Filtration
end CharacterSpace

end BMSZ.Theory
