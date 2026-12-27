import CombUnipotent.Theory.GoodTowerTensor
import CombUnipotent.Theory.GoodTowerSelection
import CombUnipotent.Theory.FamilySummands

/-! # Keeping the specified oscillator in the row registration -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

open Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds

variable {T : Tower} {C : Charts T} {W : Tensors T} {D : LocalData} {L : Stages}
  {S A : Stage} {X : Smooth A} {xs : DualPart} {x : ℕ} {t : Theta S X x}

namespace Tensors

def Assigned (W : Tensors T) (C : Charts T) (t : Theta S X x) : Prop :=
  ∀ {s z w} (u : Position C S s z) (v : Position C A s.dual w),
    W.Realization u v t.Ω

theorem assigned {s z w} (u : Position C S s z) (v : Position C A s.dual w)
    (h : W.Realization u v t.Ω) : W.Assigned C t := by
  intro s' z' w' u' v'
  have es := u'.kind.symm.trans u.kind
  have ez := u'.sign.symm.trans u.sign
  have ew := v'.sign.symm.trans v.sign
  subst s' z' w'
  exact h

/-- Keep only the selected oscillator normalizations at registered
positive-dimensional rows. This restricts the scope of local theorems. -/
def bind (W : Tensors T) (C : Charts T) (D : LocalData) : LocalData := {D with
  fullLifts := fun t ↦ {r | r ∈ D.fullLifts t ∧ W.Assigned C t} }

instance boundAssumptions [h : LocalAssumptions D] : LocalAssumptions (W.bind C D) where
  __ := h
  przebinda r hr := h.przebinda r hr.1
  goodFiltration r hr := h.goodFiltration r hr.1
  finiteTypes r hr := h.finiteTypes r hr.1
  jointHowe r hr := h.jointHowe r hr.1

theorem bound_iff :
    RegisteredRow (W.bind C D) t ↔ RegisteredRow D t ∧ W.Assigned C t := by
  constructor
  · rintro ⟨r,⟨hr,ha⟩,hu⟩
    exact ⟨⟨r,hr,hu⟩,ha⟩
  · rintro ⟨⟨r,hr,hu⟩,ha⟩
    exact ⟨r,⟨hr,ha⟩,hu⟩

theorem large [LocalAssumptions D] (r : RegisteredPlan (W.bind C D) L)
    (p : Paint (x :: xs)) (hd : 2 ≤ (L.obj p).sig.dim) :
    W.Assigned C (r.plan.next p) :=
  (bound_iff.mp (registered r p hd)).2

end Tensors

end BMSZ.Theory.GoodTower
