import CombUnipotent.Theory.GoodCoinvariantTower

/-! # From a simple quotient in a tower to its joint continuous map -/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Models.Registered
open Analysis (Kind)
open Orbit

variable {M : Models} {s : Kind} {z w : Signs} {x y : M.A}
  (k : M.Stable)

theorem related (h : (M.tower k).Corresponds s z w x y) :
    (M.dualPair s z w).Related (M.rep s.dual w x) (M.rep s z y) := by
  obtain ⟨hp,⟨hx,sx⟩,⟨hy,sy⟩,f⟩ := h
  have q := Pair.projection (P := M.dualPair s z w) (X := M.rep s.dual w x)
    ((M.tower k).coinvariants hp hx)
  exact q.related ((M.atlas s.dual w).member x hx) sx ((M.atlas s z).member y hy) sy f

end BMSZ.Theory.GoodCoinvariant.Models.Registered
