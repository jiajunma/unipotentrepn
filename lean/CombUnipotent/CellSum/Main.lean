import CombUnipotent.CellSum.Representatives
import CombUnipotent.Construction.Reduction

/-! # From (7.2) and individual Cartans to Counting §§8–9 -/

noncomputable section

namespace BMSZ.Counting.CellSum
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols
variable {xs ys : DualPart} {s : Kind} {i : Branch} {z : Signs}

variable {h : DualOrbit xs (root s)} {m : DirectSupport h i → ℕ}

/-- The pointwise input from the real Cartan decomposition on the
original primitive choices, before reducing the finite group tests. -/
def Cartan (h : DualOrbit xs (root s)) (i : Branch) (z : Signs)
    (m : DirectSupport h i → ℕ) : Prop :=
  ∀ u, m (directCell h i (Quotient.mk _ u)) = Nat.card (summand h i z u)

variable [Fintype (DirectSupport h i)]

theorem prop_8_6 (hc : Cartan h i z m) :
    (∑ v, m v) = if Relevant xs s z i then
      Nat.card (Bad.Paint (badDiagram h) s) * Nat.card (GoodIndex xs s z) else 0 := by
  rw [(compare_iff h i z m).mp hc, sum_eq, count_spec h]
  unfold Coherent
  split
  · exact Nat.card_prod _ _
  · simp

theorem paths (hc : Cartan h i z m) :
    (∑ v, m v) = Nat.card (Pieri.Indices h z i) := by
  rw [(compare_iff h i z m).mp hc, sum_eq, Pieri.card_indices]

variable {U : Type*}

/-- Corollary 8.7, including the zero for a non-relevant form. -/
theorem cor_8_7 (hev : Nat.card U = ∑ v, m v) (hc : Cartan h i z m) :
    Nat.card U = Nat.card (Coherent h z i) :=
  hev.trans ((paths hc).trans (Nat.card_congr (Pieri.prop_8_6 h z i)))

theorem validated (hz : Form xs s z) (hev : Nat.card U = ∑ v, m v) (hc : Cartan h i z m) :
    count? xs s z i = some (Nat.card U) :=
  count?_spec.mpr ⟨h,hz,(cor_8_7 hev hc).symm⟩

theorem good_part (hg : OrbitInput xs (root s)) (hev : Nat.card U = ∑ v, m v)
    (hc : Cartan h i z m) : Construction.Multiplicity U xs s z := by
  rw [Construction.Multiplicity,cor_8_7 hev hc,mixedCount_eq,good_only hg,
    ← card_family hg]
  exact Nat.card_congr (Pieri.goodEquiv hg z)

theorem good_labels (hg : OrbitInput xs (root s)) (hev : Nat.card U = ∑ v, m v)
    (hc : Cartan h i z m) :
    Nat.card U = decorations xs s * Nat.card (SpecialAt xs s z) := by
  rw [cor_8_7 hev hc, mixedCount_eq, good_only hg, card_special (s := s) hg]
  rfl

theorem irrelevant [Finite U] (hr : ¬ Relevant xs s z i)
    (hev : Nat.card U = ∑ v, m v) (hc : Cartan h i z m) : IsEmpty U :=
  thm_2_20_empty h hr (cor_8_7 hev hc)

theorem induction [Finite U] {H G B : Type*} [Finite H] [Finite G]
    (hr : Relevant xs s z i) (small : H → B) (join : B × G → U) (ind : H × G → U)
    (hs : Function.Injective small) (hj : Function.Injective join)
    (commutes : ∀ x y, ind (x,y) = join (small x,y))
    (gl : Nat.card H = Nat.card (Bad.PAP (badDiagram h) s))
    (residual : Construction.Multiplicity G (good xs s) s (reduced xs s z))
    (hev : Nat.card U = ∑ v, m v) (hc : Cartan h i z m) : Function.Bijective ind :=
  thm_2_20 h hr small join ind hs hj commutes gl
    ((residual.card h.good).trans (card_family h.good _).symm) (cor_8_7 hev hc)

end BMSZ.Counting.CellSum
