import CombUnipotent.Cartans.RealMatrixPacketSingular

/-! # Deriving the evaluation and the three packet interfaces -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Continuation Counting.JInduction Module Representation
open Counting.Continuation.Wall (Slice Grouped)
variable (P : Packet)

namespace Rows.Singular

variable {P} {D : P.Rows} (E : D.Singular)

include E

theorem hit (u : P.U) : ∃ i, P.ev (D.selected.basis i) = Pi.basisFun ℂ P.U u := by
  by_contra! hn
  let f := (Pi.basisFun ℂ P.U).coord u
  have h : f ∘ₗ P.ev = 0 := by
    apply D.selected.basis.ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.zero_apply]
    by_cases he : P.ev (D.selected.basis i) = 0
    · rw [he,map_zero]
    obtain ⟨v,hv⟩ := E.simple he
    have hne : v ≠ u := fun e ↦ hn i (by rw [hv,e])
    rw [hv]
    simp [f,Basis.coord_apply,hne]
  obtain ⟨x,hx⟩ := E.onto (Pi.basisFun ℂ P.U u)
  have he := LinearMap.congr_fun h x
  rw [LinearMap.comp_apply,hx] at he
  simp [f,Basis.coord_apply] at he

theorem fixed (g : P.H) : P.ev ∘ₗ ((realize P.cut).comp P.φ) g = P.ev := by
  apply LinearMap.ext
  intro x
  apply E.inj
  change E.embed (P.ev (realize P.cut (P.φ g) x)) = _
  rw [← E.square,D.selected.inc.isIntertwining,D.chart.action,E.stabilizer.fixes,E.square]

theorem killed (i : D.index) (h : P.ev (D.selected.basis i) = 0) :
    ∃ g : P.H, (realize P.cut (P.φ g)) (D.selected.basis i) = -D.selected.basis i := by
  obtain ⟨j,⟨g,hg⟩,hs⟩ := E.zero i (by rw [E.basis,h,map_zero])
  refine ⟨g,D.selected.inj ?_⟩
  rw [D.selected.inc.isIntertwining,map_neg,D.selected.basis_apply,hg]
  exact (D.highest.comparison.walls.walls j).neg _ hs

def evaluation : Evaluation ((realize P.cut).comp P.φ) D.index P.U (P.U → ℂ) where
  ev := P.ev
  basal := D.selected.basis
  irr := Pi.basisFun ℂ P.U
  lift u := (E.hit u).choose
  hit u := (E.hit u).choose_spec
  survives i hi := by
    obtain ⟨u,h⟩ := E.simple hi
    exact ⟨u,(E.distinct hi (h.trans (E.hit u).choose_spec.symm)).symm⟩
  wall := E.killed
  fixed := E.fixed

theorem translation : P.Translation := by
  let e := E.evaluation
  refine ⟨{ ev := e.ev
            basal := e.basal.reindex E.indexEquiv
            irr := e.irr
            lift := E.indexEquiv ∘ e.lift
            hit := fun u ↦ by simp [e.hit]
            survives := ?_
            wall := ?_
            fixed := e.fixed },rfl,rfl⟩
  · intro i hi
    rw [Basis.reindex_apply] at hi
    obtain ⟨u,hu⟩ := e.survives _ hi
    exact ⟨u,by rw [Function.comp_apply,hu,E.indexEquiv.apply_symm_apply]⟩
  · intro i
    rw [Basis.reindex_apply]
    exact e.wall _

end Rows.Singular

/-- A common realization for all three packet statements, with one
additional weak dual for each real cell. -/
def CellTheory : Prop := ∃ D : P.Rows, Nonempty D.Singular ∧ ∀ z, Nonempty (P.DualCell z)

theorem CellTheory.translation {P : Packet} (h : P.CellTheory) : P.Translation := by
  obtain ⟨_,⟨E⟩,_⟩ := h
  exact E.translation

theorem CellTheory.filtration {P : Packet} (h : P.CellTheory) : P.Filtration := by
  obtain ⟨D,_⟩ := h
  exact D.filtration

theorem CellTheory.weakDuals {P : Packet} (h : P.CellTheory) : P.WeakDuals := by
  obtain ⟨D,_,h⟩ := h
  exact P.weak_of_cells D (fun z ↦ (h z).some)

end BMSZ.Theory.Packet
