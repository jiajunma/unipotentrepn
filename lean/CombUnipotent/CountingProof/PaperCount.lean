import CombUnipotent.CountingProof.PaperFamily
import CombUnipotent.CountingProof.BadPaper
import CombUnipotent.CountingProof.QuaternionicSupportMixed

/-! # From the actual cells to both counts on an arbitrary dual orbit -/

namespace BMSZ.Counting.Cells
open Analysis (Kind)
open DualPart Orbit
variable {xs : DualPart} {s : Kind} {z : Signs} {i : Branch}

/-- Pairs of bad and good paintings in Corollary 8.7, with the
common dots of Definition 2.24 on each factor. -/
def Indices (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) : Type :=
  if Relevant xs s z i then
    Bad.Corrected (badDiagram h) s × All (good xs s) s (reduced xs s z)
  else Empty

def coherent (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Indices h z i ≃ Coherent h z i := by
  unfold Indices Coherent
  split
  · exact Equiv.prodCongr (Bad.correctedEquiv _ _) (allEquiv (s := s) h.good _).symm
  · exact Equiv.refl _

noncomputable def branching (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Pieri.Indices h z i ≃ Indices h z i :=
  (Pieri.prop_8_6 h z i).trans (coherent h z i).symm

theorem counting_iff {n : ℕ} :
    count? xs s z i = some n ↔
      ∃ h : DualOrbit xs (root s), Form xs s z ∧ Nat.card (Indices h z i) = n := by
  rw [count?_spec]
  apply exists_congr
  intro h
  rw [Nat.card_congr (coherent h z i)]

/-- Actual general linear diagrams, special paintings, primitive
choices and the determinant bit on the residual group. -/
def Full (h : DualOrbit xs (root s)) (z : Signs) : Type :=
  if Fits xs s z then
    TypeA.Paper.PAPGL (quaternionic s) (badDiagram h) ×
      (Special (good xs s) s (reduced xs s z) × Construction.Markings (good xs s) s) ×
      Fin (Construction.twists (good xs s) s)
  else Empty

def induced (h : DualOrbit xs (root s)) (z : Signs) :
    Full h z ≃ Construction.Induced h z := by
  unfold Full Construction.Induced Construction.Labels Construction.ExtendedAt
  split
  · exact Equiv.prodCongr (Bad.glBoxes _ _)
      (Equiv.prodCongr (Equiv.prodCongr (specialEquiv (s := s) h.good _).symm (Equiv.refl _))
        (Equiv.refl _))
  · exact Equiv.refl _

noncomputable def allToFull (h : DualOrbit xs (root s)) (z : Signs) :
    Indices h z .I × Fin (Construction.twists (good xs s) s) ≃ Full h z :=
  (Equiv.prodCongr (coherent h z .I) (Equiv.refl _)).trans
    ((Construction.inducedEquiv h z).trans (induced h z).symm)

theorem construction_iff {n : ℕ} :
    Construction.count? xs s z = some n ↔
      ∃ h : DualOrbit xs (root s), Form xs s z ∧ Nat.card (Full h z) = n := by
  rw [Construction.count?_spec]
  apply exists_congr
  intro h
  rw [Nat.card_congr (induced h z)]

theorem finiteAll (h : OrbitInput xs (root s)) (z : Signs) : Finite (All xs s z) :=
  Finite.of_equiv _ (allEquiv h z)

theorem finiteSpecial (h : OrbitInput xs (root s)) (z : Signs) : Finite (Special xs s z) :=
  Finite.of_equiv _ (specialEquiv h z)

instance (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Finite (Indices h z i) := by
  have hf : Finite (Coherent h z i) := by unfold Coherent; split <;> infer_instance
  exact Finite.of_equiv _ (coherent h z i).symm

instance (h : DualOrbit xs (root s)) (z : Signs) : Finite (Full h z) :=
  Finite.of_equiv _ (induced h z).symm

theorem cells_nonempty (h : DualOrbit xs (root s)) (hz : Form xs s z) (i : Branch) :
    Nonempty (Indices h z i) ↔ Supported xs s z i :=
  (coherent h z i).nonempty_congr.trans (coherent_nonempty_iff h hz i)

theorem full_nonempty (h : DualOrbit xs (root s)) (hz : Form xs s z) :
    Nonempty (Full h z) ↔ Supported xs s z .I := by
  rw [← (allToFull h z).nonempty_congr, ← cells_nonempty h hz]
  have hpos : 0 < Construction.twists (good xs s) s := by
    unfold Construction.twists
    split <;> decide
  exact ⟨fun ⟨x⟩ ↦ ⟨x.1⟩, fun ⟨x⟩ ↦ ⟨(x, ⟨0, hpos⟩)⟩⟩

end BMSZ.Counting.Cells
