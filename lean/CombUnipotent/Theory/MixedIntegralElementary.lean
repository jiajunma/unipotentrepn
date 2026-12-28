import CombUnipotent.Theory.MixedIntegralMetric
import CombUnipotent.Theory.GoodIntegralTowerAction

/-! # Elementary residual vectors in the completed inducing tensor -/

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

/-- A pure tensor whose second factor is obtained from one elementary
oscillator vector at every step of the actual residual plan. -/
abbrev Term :=
  X.V × {x : (W.plan.rep W.R.p).E // Elementary W.plan W.R.p x}

def value (p : Term X W) : CompletedTensor X.V Y.V :=
  pureTensor p.1 (W.data.i p.2.val)

def total (l : List (Term X W)) : CompletedTensor X.V Y.V :=
  (l.map (value X W)).sum

theorem total_cons (p : Term X W) (l : List (Term X W)) :
    total X W (p :: l) = value X W p + total X W l := by
  simp [total]

def tensors : AddSubmonoid (CompletedTensor X.V Y.V) where
  carrier := Set.range (total X W)
  zero_mem' := ⟨[],by simp [total]⟩
  add_mem' := by
    rintro _ _ ⟨l,rfl⟩ ⟨k,rfl⟩
    exact ⟨l ++ k,by simp [total]⟩

theorem dense : DenseRange (total X W) := by
  let P := (tensors X W).topologicalClosure
  intro z
  change z ∈ P
  refine CompletedTensor.induct (P := fun z ↦ z ∈ P) z isClosed_closure ?_
    (fun _ _ hx hy ↦ P.add_mem hx hy)
  intro x y
  obtain ⟨v,rfl⟩ := W.data.i.surjective y
  refine GoodIntegral.extend W.plan W.R.p
    (fun w ↦ pureTensor x (W.data.i w) ∈ P) ?_ ?_ ?_ v
  · exact isClosed_closure.preimage
      (continuous_pureTensor.comp (continuous_const.prodMk W.data.i.continuous))
  · intro v hv
    apply subset_closure
    exact ⟨[(x,⟨v,hv⟩)],by simp [total,value]⟩
  intro v w hv hw
  rw [map_add]
  change CompletedTensor.pure x (W.data.i v + W.data.i w) ∈ P
  rw [map_add]
  exact P.add_mem hv hw

end ElementaryTensor

end BMSZ.Theory.MixedIntegral
