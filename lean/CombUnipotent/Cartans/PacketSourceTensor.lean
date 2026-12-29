import CombUnipotent.Cartans.PacketSource
import CombUnipotent.Cartans.PacketSourceProjection

/-! # Constructing the return input from an additive character map -/

noncomputable section

namespace BMSZ.Theory.Packet.Source
open scoped Classical
open Counting Counting.Continuation Counting.JInduction Counting.Symbols
open DualPart DualPart.Weyl Orbit


open Module Representation Wall

section Additivity

variable {R V I J : Type} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V]
  {M : Fibre R} {A : I → Fibre R} {Y : J → Fibre R}

/-- Only values on members of the filtration matter. The class map is
already composed with projection onto the chosen central character. -/
structure Classes (M : Fibre R) (A : I → Fibre R) (Y : J → Fibre R) (v : I → V) where
  read : Submodule ℂ M.V → V
  zero : read ⊥ = 0
  add {U L : Submodule ℂ M.V} {i : I} : U ≤ L → Factor M (A i) U L →
    read L = read U + v i
  discard {U L : Submodule ℂ M.V} {j : J} : U ≤ L → Factor M (Y j) U L → read L = read U

theorem Classes.projected {v : I → V} (C : Classes M A Y v)
    {U : Submodule ℂ M.V} {l : List (I ⊕ J)} (h : Series M (Sum.elim A Y) U l) :
    C.read U = ((project l).map v).sum := by
  induction h with
  | nil => exact C.zero
  | @add U L l i _ le f ih =>
    cases i with
    | inl k =>
      rw [C.add (i := k) le f,ih]
      simp [project]
    | inr k =>
      rw [C.discard (j := k) le f,ih]
      simp [project]
      rfl

end Additivity

variable {P : Packet} {D : P.Rows} (E : D.RegularInput)

/-- Additive classes of the unprojected tensor series, with the
finite-dimensional tensor product realized in a coherent chart. -/
structure Translation where
  chart : Chart D.highest.A (rightAction D)
  ext : Extremal chart P.φ E.block.ν
  η : D.highest.L
  near : Nearest ext η
  extremes : Extremes ext
  ι : Type
  [finite : Fintype ι]
  [decide : DecidableEq ι]
  Δ : D.highest.R →ₐ[ℂ] Matrix ι ι D.highest.R
  T : Vertex D → Fibre D.highest.R
  tensor (k : Vertex D) : Fibre.Tensor Δ (E.Y k) (T k)
  Other : Type
  other : Other → Fibre D.highest.R
  factors : Vertex D → List (Vertex D ⊕ Other)
  series (k : Vertex D) :
    Series (T k) (Sum.elim D.highest.comparison.B other) ⊤ (factors k)
  separates (e : Other) (k : Vertex D) : Separated (other e) (D.highest.comparison.B k)
  simple (k : Vertex D) : (D.highest.comparison.B k).Simple
  classes (k : Vertex D) : Classes (T k) D.highest.comparison.B other
    (fun i ↦ chart.value (E.block.ν + η) (D.highest.c i))
  whole (k : Vertex D) : (classes k).read ⊤ =
    ext.project (E.block.ν + η)
      (chart.equations.tensor (ext.rep η) (chart.value E.block.ν (D.highest.c k)))

attribute [instance] Translation.finite Translation.decide

namespace Translation

variable {E} (T : Translation E)

/-- Additivity, extreme weights and coherent continuation supply the
composition multiplicity matrix without a translation-matrix input. -/
def out : Out E where
  ι := T.ι
  Δ := T.Δ
  T := T.T
  tensor := T.tensor
  Other := T.Other
  other := T.other
  factors := T.factors
  series := T.series
  separates := T.separates
  simple := T.simple
  formula k := T.extremes.formula T.near D.highest.c k _
    ((T.whole k).symm.trans ((T.classes k).projected (T.series k)))

theorem count (M : T.out.Maximal) (A : Geometry M) (C : Cells D) (hh : A.Hotta C)
    (dual : ∀ z, Nonempty (P.DualCell z)) (formula : D.Formula) :
    Nat.card P.U = Counting.count P.xs P.s P.z P.i :=
  A.count C hh dual formula

end Translation

end BMSZ.Theory.Packet.Source
