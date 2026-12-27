import CombUnipotent.Cartans.BGlobal

/-! # The cross orbit character at every element of the integral Weyl group -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Cartans Orbit Symbols Continuation

variable {xs : DualPart} {p q : ℕ} {h : DualOrbit xs (root .B)} {i : Branch}

theorem source_eval (h : DualOrbit xs (root .B)) (i : Branch) (k : SourceIndex .B (p,q))
    (w : integralPair xs .B) :
    sources h i (p,q) k w =
      sourceTrace (Bpart xs .B) (badSource .B k.1) w.1 *
      sourceTrace (Gpart xs .B) (bSource (GoodTerm.sizes k.2)) w.2 := by
  obtain ⟨b,z⟩ := k
  cases z <;> rfl

namespace Live

variable (k : Live h i p q)

abbrev badSizes : ℕ × Unit × ℕ × ℕ := k.val.1
abbrev goodSizes : GoodSizes := GoodTerm.sizes k.val.2

abbrev representative :=
  standard k.badSizes.1 k.goodSizes.1 k.badSizes.2.2.1 k.badSizes.2.2.2
    k.goodSizes.2.2 k.goodSizes.2.1.1 k.goodSizes.2.1.2

abbrev group :=
  Ambient k.badSizes.1 k.goodSizes.1 k.badSizes.2.2.1 k.badSizes.2.2.2
    k.goodSizes.2.2 k.goodSizes.2.1.1 k.goodSizes.2.1.2

def badLetters (hn : p + q = 2 * (Gpart xs .B).S.rank + 1) :
    (Bpart xs .B).I ≃ (badSource .B k.val.1).K :=
  Fintype.equivOfCardEq ((rank_bad_part h).trans ((live h i hn k.val).mp k.property).symm)

def goodLetters (hn : p + q = 2 * (Gpart xs .B).S.rank + 1) :
    (Gpart xs .B).I ≃ (bSource k.goodSizes).K :=
  Fintype.equivOfCardEq (GoodTerm.rank k.val.2 hn).symm

def toAmbient (hn : p + q = 2 * (Gpart xs .B).S.rank + 1) :
    integralPair xs .B ≃* k.group :=
  (fullEquiv (c := Bpart xs .B) (S := badSource .B k.val.1) rfl (k.badLetters hn)).prodCongr
    (fullEquiv (c := Gpart xs .B) (S := bSource k.goodSizes) rfl (k.goodLetters hn))

/-- Comparison before any primitive selection, irreducible label or multiplicity test. -/
theorem character (hn : p + q = 2 * (Gpart xs .B).S.rank + 1) (w : integralPair xs .B) :
    k.representative.orbitLine.induced.character (k.toAmbient hn w) =
      sources h i (p,q) k.val w := by
  rw [source_eval,sourceTrace_eq (k.badLetters hn),sourceTrace_eq (k.goodLetters hn)]
  unfold representative
  rw [induced_character]
  exact char_outer _ _ (rename (k.badLetters hn) w.1.val) (rename (k.goodLetters hn) w.2.val)

end Live

theorem cross_character (h : DualOrbit xs (root .B)) (hz : Form xs .B (p,q))
    (hf : Fits xs .B (p,q)) (i : Branch)
    {e : ∀ x : Cartan p q, Coordinates xs ≃ x.axes} (z : AllOrbits e) (w : integralPair xs .B) :
    let k := crossList h hz hf i e z
    k.representative.orbitLine.induced.character (k.toAmbient (residual_rank h hz hf) w) =
      sources h i (reduced xs .B (p,q)) k.val w :=
  Live.character _ _ _

end BMSZ.Counting.CartanB
