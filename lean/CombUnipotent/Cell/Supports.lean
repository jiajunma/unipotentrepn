import CombUnipotent.Cell.Chain

/-! # The ordered supports of the two J-induction computations -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section

open DualPart DualPart.Weyl Orbit
open Analysis (Kind)
variable {xs : DualPart} {s : Kind} {γ : RootType}

abbrev G (xs : DualPart) (γ : RootType) := Chain (goodBoard xs γ) (factors xs)
abbrev B (xs : DualPart) (s : Kind) := Chain (badBoard xs s) (factors (doubleRows xs))

def goodEnd (c : G xs γ) := c.shape (halves xs 0)
def badEnd (c : B xs s) := c.shape (halves (doubleRows xs) 0)

def selectedChain (h : OrbitInput xs γ) (w : Selected xs γ) : G xs γ :=
  (goodPaths h w).toChain (widths h.sorted) (good_output h w)

theorem selected_end (h : OrbitInput xs γ) (w : Selected xs γ) :
    goodEnd (selectedChain h w) = shapes xs γ w.val :=
  (goodPaths h w).toChain_end (widths h.sorted) (good_output h w)

def goodChains (h : OrbitInput xs γ) : Selected xs γ ≃ G xs γ :=
  Equiv.ofBijective (selectedChain h) ⟨by
    intro w v he
    have hs := congrArg goodEnd he
    rw [selected_end,selected_end] at hs
    exact Subtype.ext ((ordered_iff w.prop v.prop).mp hs),by
    intro c
    obtain ⟨w,hw⟩ := (good_support h (goodEnd c)).mp ⟨c.path,c.path_reads _⟩
    exact ⟨w,Chain.end_injective (widths h.sorted) ((selected_end h w).trans hw)⟩⟩

theorem goodChains_end (h : OrbitInput xs γ) (w : Selected xs γ) :
    goodEnd (goodChains h w) = shapes xs γ w.val := selected_end h w

theorem bad_end (hs : xs.SortedGE) (h : Bad.Valid xs s) (c : B xs s) :
    badEnd c = Bad.shapes (diagram xs hs) :=
  (c.path_reads _).unique (bad_output hs h c.path)

def badChain (hs : xs.SortedGE) (h : Bad.Valid xs s) : B xs s :=
  (badPaths hs s ()).toChain (widths (glRaw_sorted [] xs)) (bad_output hs h _)

def badChains (hs : xs.SortedGE) (h : Bad.Valid xs s) : Unit ≃ B xs s where
  toFun _ := badChain hs h
  invFun _ := ()
  left_inv _ := rfl
  right_inv c := Chain.end_injective (widths (glRaw_sorted [] xs))
    ((bad_end hs h _).trans (bad_end hs h c).symm)

abbrev Stages (xs : DualPart) (s : Kind) := B (bad xs s) s × G (good xs s) (root s)

def allChains (h : DualOrbit xs (root s)) :
    Selected (good xs s) (root s) ≃ Stages xs s :=
  (Equiv.punitProd _).symm.trans
    (Equiv.prodCongr (badChains h.gl_sorted (Bad.valid_gl h)) (goodChains h.good))

theorem allChains_end (h : DualOrbit xs (root s)) (w : Selected (good xs s) (root s)) :
    (badEnd (allChains h w).1,goodEnd (allChains h w).2) =
      (Bad.shapes (badDiagram h),shapes (good xs s) (root s) w.val) :=
  by
    apply Prod.ext
    · exact bad_end h.gl_sorted (Bad.valid_gl h) (allChains h w).1
    · exact goodChains_end h.good w

end

end BMSZ.Counting.Symbols
