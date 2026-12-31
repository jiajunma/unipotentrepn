import CombUnipotent.Theory.FineFamily

/-! # Read occurrence and actual irreducibility from a filtration of the character model -/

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

namespace Filtration

omit hCharacterIndependent hCharacterAdditive in
theorem null_of_zero (h : X.Filtration π A w) (hw : w = 0) : Subsingleton A.V := by
  cases h with
  | zero _ h => exact h
  | step j _ _ _ _ =>
    have := DFunLike.congr_fun hw j
    simp at this

omit hCharacterIndependent hCharacterAdditive in
theorem matched {i : I} (h : X.Filtration π A w) (hw : w = Finsupp.single i 1) :
    Nonempty (Action.Match (π i) A) := by
  cases h with
  | zero _ _ =>
    have := DFunLike.congr_fun hw i
    simp at this
  | @step _ _ n j t _ _ e =>
    have he : j = i := by
      by_contra hn
      have := DFunLike.congr_fun hw j
      simp [Ne.symm hn] at this
    subst j
    have hn : n = 0 := add_right_cancel (hw.trans (zero_add _).symm)
    exact ⟨e.match_of_zero (t.null_of_zero hn)⟩

theorem extension {b : X.Block I} {U Y : Action G} {n : I →₀ ℕ}
    (hx : X ∈ D.characters G) (e : ShortExact U A Y)
    (sub : X.Filtration b.π U n) (whole : X.Filtration b.π A w)
    (quot : X.Filtration b.π Y v) :
    w = n + v := by
  have hc : b.expand (complexify w) = b.expand (complexify n + complexify v) := by
    rw [map_add]
    change X.record b.π _ = X.record b.π _ + X.record b.π _
    rw [← whole.character hx,← sub.character hx,← quot.character hx]
    exact (hCharacterAdditive.out X hx).2 _ sub.member _ whole.member _ quot.member e
  ext i
  have hi := DFunLike.congr_fun (b.injective hx hc) i
  simp only [complexify_apply,add_apply] at hi ⊢
  exact_mod_cast hi

end Filtration
end CharacterSpace

end BMSZ.Theory
