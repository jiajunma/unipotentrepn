import CombUnipotent.Cartans.RealMatrixPacketRegularBasis

/-! # The regular Cartan formula on the common packet of coherent families -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Continuation Counting.JInduction Module Representation
open Counting.Continuation.Wall (Slice Grouped)
variable (P : Packet)

namespace Rows
variable {P} (D : P.Rows)

/-- A classical regular character statement. The standard vectors need
no assumed linear independence. The labels are actual Cartan parameters,
with the chosen regular weight as origin for lattice translations. -/
structure Formula where
  labels : P.matrixTable.RealLabels P.chambers D.highest.L
  locus : labels.Locus
  μ : D.highest.L
  classify : (Σ z, (D.data z).I) ≃ P.matrixTable.Space
  std : P.matrixTable.Space → P.whole.V
  height : P.matrixTable.C → ℕ
  observe : ℕ → D.chart.U →ₗ[ℂ] locus.Values
  vanishes (x : P.matrixTable.Space) (g : P.G) (n : ℕ) :
    g ∈ insert 1 (Set.range P.simple) → height x.1 < n →
    observe n (D.chart.value (D.highest.A.act g⁻¹ μ) (std x)) = 0
  leading (x : P.matrixTable.Space) (g : P.G) : g ∈ insert 1 (Set.range P.simple) →
    observe (height x.1) (D.chart.value (D.highest.A.act g⁻¹ μ) (std x)) =
      ∑ n : labels.N (labels.torus x.1),
        CartanD.sign _ _ _ _ (P.chambers x.1).axial (labels.normal x.1 n) •
          locus.restrict (labels.character x.1 n
            (P.matrixTable.incl g * (show P.matrixTable.ambient from x.2.out)))

namespace Formula

variable {D} (F : D.Formula)

theorem basis : ∃ B : Basis P.matrixTable.Space ℂ P.whole.V, ∀ i, B i = F.std i := by
  apply Cartans.OrbitTable.basis_from_restrictions (D.b.reindex F.classify) F.std
    (fun x ↦ F.height x.1) (fun n ↦ F.observe n ∘ₗ D.chart.value F.μ)
    F.locus.numerator.value F.locus.numerator.linearIndependent
  · intro x n h
    have e := F.vanishes x 1 n (Set.mem_insert _ _) h
    rw [inv_one,D.highest.A.one] at e
    exact e
  · intro x
    have e := F.leading x 1 (Set.mem_insert _ _)
    rw [inv_one,D.highest.A.one,map_one,one_mul] at e
    exact e

def restrictions : P.matrixTable.Restrictions P.chambers D.chart P.simple where
  U := F.locus.Values
  formula := F.locus.numerator
  μ := F.μ
  b := F.basis.choose
  height := F.height
  observe := F.observe
  vanishes x g n h k := by rw [F.basis.choose_spec]; exact F.vanishes x g n h k
  leading x g h := by rw [F.basis.choose_spec]; exact F.leading x g h

include F in
theorem standard : P.matrixCartans.Standard :=
  F.restrictions.standard D.highest.comparison.walls.generates

end Formula
end Rows

end BMSZ.Theory.Packet
