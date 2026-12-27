import CombUnipotent.Cartans.RealParameterDoubleOrder
import CombUnipotent.Theory.Packet

/-! # The highest weight comparison for a prescribed packet -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Continuation Counting.JInduction Module Representation
open Counting.Continuation.Wall (Slice Grouped)
variable (P : Packet)

variable {I : Type} {X : FDRep ℂ P.G} {b : Basis I ℂ X.V}

/-- Highest weight modules, the two-sided cell data of Joseph and
Barbasch--Vogan, and the classical wall and character formulas. -/
structure Highest (X : FDRep ℂ P.G) (b : Basis I ℂ X.V) where
  R : Type
  [ring : Ring R]
  [alg : Algebra ℂ R]
  L : Type
  [ladd : AddCommGroup L]
  A : RealTorus.Coherent.Coset P.G L
  H : Type
  [grp : Group H]
  [fin : Finite H]
  J : Type
  r : J → H × P.G
  C : Type
  [fintype : Fintype C]
  K : C → Type
  [finite : ∀ z, Fintype (K z)]
  Y : FDRep ℂ (H × P.G)
  c : Basis (Σ z, K z) ℂ Y.V
  Q : C → FDRep ℂ (H × P.G)
  d : ∀ z, Basis (K z) ℂ (Q z).V
  order : Wall.DoubleOrder P.res P.special P.family r (realize Y) Q c d
  a : I → Σ z, K z
  comparison : Wall.Comparison R A P.simple (realize X)
    (Wall.lhs (realize Y)) (Wall.rhs (realize Y)) a b c

attribute [instance] Highest.ring Highest.alg Highest.ladd Highest.grp Highest.fin
  Highest.fintype Highest.finite

namespace Highest

variable {P} (D : P.Highest X b)

def label (i : I) : P.L := D.order.label (D.a i).1

theorem special (i : I) : P.special (D.label i) := D.order.distinguished _

theorem cell_constant {i j : I} (h : j ∈ Wall.cell (realize X) b i) : D.label i = D.label j := by
  have he := D.comparison.walls.transport D.comparison.primitive h.1
  have hf := D.comparison.walls.transport D.comparison.primitive h.2
  exact congrArg D.order.label ((D.order.rows.partition _ _).mp
    ⟨(Wall.mixed _ _ _).mp he,(Wall.mixed _ _ _).mp hf⟩)

variable {Y : FDRep ℂ P.G} {E : Type} {e : Basis E ℂ Y.V}

theorem bound (M : Slice P.simple (realize X) (realize Y) b e) (n : P.L)
    (h : P.res.mult (realize Y) n ≠ 0) :
    P.family (D.label (M.embedding M.origin)) ≤ P.family n :=
  D.order.formula_4_17 D.comparison M n h

theorem associated (M : Slice P.simple (realize X) (realize Y) b e)
    {n : P.L} (h : D.label (M.embedding M.origin) = n) (data : P.CellData Y n) :
    P.Associated Y n := by
  subst n
  exact ⟨D.special _,D.bound M,⟨data⟩⟩

end Highest

end BMSZ.Theory.Packet
