import CombUnipotent.Theory.TypeAPacketMatch
import CombUnipotent.Theory.GoodTowerAtlas
import CombUnipotent.Theory.TowerPlan

/-! # Finding each initial class among the smooth representatives -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

variable {T : Tower} {C : Charts T} {A : Atlas T} {M : LiftPlan}
  {S : Stage} {X : Smooth S} {s : Kind} {z : Signs}

/-- Continuous unitary characters on the groups at the empty partition
are objects in the smooth category. -/
def Lines (A : Atlas T) (C : Charts T) : Prop :=
  ∀ {S : Stage} {s z} (u : Position C S s z), S.rows = [] →
    ∀ χ : UnitaryCharacter S.G, GLUnitary.line (χ.val.comp u.group.symm.toMonoidHom) ∈
      (A s z).cw

theorem scalar (h : Lines A C) (u : Position C S s z) (e : S.rows = []) (v : Line X) :
    ∃ a, C.Presents X a := by
  let χ := v.character.val.comp u.group.symm.toMonoidHom
  have hx : GLUnitary.line χ ∈ (A s z).cw := h u e v.character
  obtain ⟨a,ha,⟨m⟩⟩ := (A s z).complete _ hx
  refine ⟨a,u.presents.mpr ⟨ha,v.coord.trans (equivalence m),fun g x ↦ ?_⟩⟩
  change equivalence m (v.coord (X.π g x)) = (T.rep s z a).act (u.group g)
    (equivalence m (v.coord x))
  refine Eq.trans ?_ (intertwines m (u.group g) (v.coord x))
  apply congrArg (equivalence m)
  change v.coord (X.π g x) = v.character.val (u.group.symm (u.group g)) * v.coord x
  rw [u.group.symm_apply_apply,v.equivariant]

theorem initial (h : Lines A C) (b : TowerForms M C) (p : Paint []) :
    ∃ a, C.Presents (M.rep p) a := by
  have hv : ∃ v : Line (M.rep p), v.Correct := by
    rw [LiftPlan.rep,LiftPlan.build]
    exact (M.seed p).choose_spec.2
  exact scalar h (b.out p) (M.labels p).rows hv.choose

end BMSZ.Theory.GoodTower
