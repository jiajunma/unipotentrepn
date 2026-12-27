import CombUnipotent.Cartans.BOrbitEntry
import CombUnipotent.Cartans.BParameters

/-! # The type B source identity for the original cross orbit without choosing its representative -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Cartans Orbit Symbols Continuation

variable {xs : DualPart} {p q : ℕ}

/-- The two integral components in type B are the full signed groups. -/
def integral (xs : DualPart) :
    integralPair xs .B ≃* IntegralWeyl (Bpart xs .B).I (Gpart xs .B).I :=
  (fullEquiv (c := Bpart xs .B) (S := (Bpart xs .B).S) rfl (Equiv.refl _)).prodCongr
    (fullEquiv (c := Gpart xs .B) (S := (Gpart xs .B).S) rfl (Equiv.refl _))

variable (h : DualOrbit xs (root .B)) (hz : Form xs .B (p,q)) (hf : Fits xs .B (p,q))
  (i : Branch) (e : ∀ x : Cartan p q, Coordinates xs ≃ x.axes)
  (x : Cartan p q) (v : Frame (e x))

/-- A direct equality of class functions for every identification, without
ordering the complex pairs or normalizing the split signs of the input. -/
theorem frame_character (w : integralPair xs .B) :
    v.orbitLine.induced.character (integral xs w) =
      sources h i (reduced xs .B (p,q)) (crossList h hz hf i e (orbitOf e x v)).val w := by
  let k := crossList h hz hf i e (orbitOf e x v)
  obtain ⟨ht,hu,hc,hd,hl,hs,hr⟩ := entry_sizes h e x v hz hf i
  have hn := residual_rank h hz hf
  refine Eq.trans ?_ (k.character hn w)
  exact Frame.to_standard v
    (s' := k.goodSizes.2.1.1) (r' := k.goodSizes.2.1.2)
    (t := k.badSizes.1) (u := k.goodSizes.1)
    (c := k.badSizes.2.2.1) (d := k.badSizes.2.2.2) (l := k.goodSizes.2.2)
    (k.badLetters hn) (k.goodLetters hn) ht hu hc hd hl hs hr (integral xs w)

/-- In particular the result is independent of the chosen representative
of the actual component character and identification. -/
theorem local_character (a : LocalParameter (e x)) (w : integralPair xs .B) :
    let u := (Frame.localEquiv (e x)).symm a
    u.orbitLine.induced.character (integral xs w) =
      sources h i (reduced xs .B (p,q)) (crossList h hz hf i e (orbitOf e x u)).val w :=
  frame_character h hz hf i e x _ w

end BMSZ.Counting.CartanB
