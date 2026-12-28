import CombUnipotent.Theory.MixedIntegralCompactSum

/-! # Reading a finite Gram table in the completed Levi tensor -/

noncomputable section

namespace BMSZ.Theory.MixedIntegral
open Filter Topology
open scoped Classical
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodIntegral GoodIntegral.TowerBounds

namespace ElementaryTensor

variable {T : Tower} {C : Charts T} {s : Kind} {z : Signs} {a : T.A}
  {S : Stage} {u : Position C S s z} {h : OrbitInput S.rows (root s)}
  {t : Labels S.rows s z} {Y : Action (T.G s z)}
  {G : Type} [_root_.Group G] (X : Action G) (W : Actual u h t a Y)

variable {X} (A : Metric X)
  {I J : Type} [Fintype I] [Fintype J]

/-- Exact evaluation in the completed tensor, with simultaneous evaluation
to arbitrary accuracy by independent compact cutoffs in the residual plan.
The same approximating vector is used in both slots of the matrix. -/
def Readout (w : I → ℝ) (y : I → J → CompletedTensor X.V Y.V) (Q : J → J → ℂ) : Prop :=
  (∀ j k, Q j k = Sampling.gram w (packetForm W A).B y j k) ∧
  ∀ U ∈ 𝓝 y, ∀ ε : ℝ, 0 < ε →
    ∃ z : I → J → List (Term X W), (fun i j ↦ total X W (z i j)) ∈ U ∧
      ∃ R : ℝ, 0 ≤ R ∧ ∀ rs : List ℝ, rs.length = S.rows.length → (∀ r ∈ rs, R ≤ r) →
        ∀ j k, ‖Q j k - ∑ i, w i • compactSum W A (z i j) (z i k) rs‖ < ε

theorem readout (w : I → ℝ) (y : I → J → CompletedTensor X.V Y.V) (Q : J → J → ℂ)
    (hq : ∀ j k, Q j k = Sampling.gram w (packetForm W A).B y j k) :
    Readout W A w y Q := by
  refine ⟨hq,fun _ hU ε hε ↦ ?_⟩
  rw [show Q = Sampling.gram w (packetForm W A).B y from funext fun j ↦ funext (hq j)]
  exact Sampling.simultaneous (dense X W) (packet_continuous W A) (sum_limit W A) w y hU hε

end ElementaryTensor

end BMSZ.Theory.MixedIntegral
