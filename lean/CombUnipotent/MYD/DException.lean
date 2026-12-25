import CombUnipotent.MYD.CMImage
import CombUnipotent.MYD.DescentSignature

/-!
# The interval in the D exception

The endpoint condition of Lemma 3.12 suffices for a legal change of
color. Its use in Definition 3.14 and in the tail rule needs the
interval condition of Counting §10.4(a).
-/

namespace PBP

/-- The printed endpoint test, with zero-based coordinates. -/
def endpointD (τ : PBP) : Prop :=
  let m := τ.P.shape.colLen 1
  let n := τ.P.shape.colLen 0
  m = τ.Q.shape.colLen 0 + 1 ∧
    τ.P.paint (m - 1) 0 = .r ∧ τ.P.paint (m - 1) 1 = .c ∧
    (τ.P.paint (n - 1) 0 = .r ∨ τ.P.paint (n - 1) 0 = .d)

instance (τ : PBP) : Decidable τ.endpointD := by unfold endpointD; infer_instance

/-- The change removes exactly those endpoint cases with an intervening c. -/
theorem correctD_iff (τ : PBP) : τ.correctD ↔ τ.endpointD ∧ .c ∉ τ.excessD := by
  have hle := τ.P.shape.colLen_anti 0 1 (by decide)
  constructor
  · rintro ⟨hm,hr,hc,ha⟩
    refine ⟨⟨hm,hr,hc,ha _ (by omega) (by omega)⟩,?_⟩
    intro he
    obtain ⟨i,hi,hj,h⟩ := excessD_mem.mp he
    have := ha i hj (by omega)
    simp [h] at this
  · rintro ⟨⟨hm,hr,hc,_⟩,hn⟩
    refine ⟨hm,hr,hc,?_⟩
    intro i hi hl
    have h := τ.mono_P _ 0 i 0 hl le_rfl (YoungDiagram.mem_iff_lt_colLen.mpr hi)
    rw [hr] at h
    have hne : τ.P.paint i 0 ≠ .c := fun e ↦ hn (excessD_mem.mpr ⟨i,by omega,hi,e⟩)
    revert h hne
    cases τ.P.paint i 0 <;> decide

/-- In Counting the upper left r is implicit in the interval test. -/
theorem correctD_interval (τ : PBP) :
    τ.correctD ↔ τ.P.shape.colLen 1 = τ.Q.shape.colLen 0 + 1 ∧
      τ.P.paint (τ.Q.shape.colLen 0) 1 = .c ∧
      ∀ i < τ.P.shape.colLen 0, τ.Q.shape.colLen 0 ≤ i →
        τ.P.paint i 0 = .r ∨ τ.P.paint i 0 = .d := by
  constructor
  · rintro ⟨hm,_,hc,ha⟩
    rw [hm, Nat.add_sub_cancel] at hc ha
    exact ⟨hm,hc,ha⟩
  · rintro ⟨hm,hc,ha⟩
    unfold correctD
    simp only [hm, Nat.add_sub_cancel]
    refine ⟨trivial,?_,hc,ha⟩
    have hle := τ.P.shape.colLen_anti 0 1 (by decide)
    rcases ha _ (by omega) le_rfl with hr|hd
    · exact hr
    have h := τ.mono_P (τ.Q.shape.colLen 0) 0 _ 1 le_rfl (by decide)
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    rw [hd,hc] at h
    exact ((by decide : ¬ DRCSymbol.d.layerOrd ≤ DRCSymbol.c.layerOrd) h).elim

/-- Agreement with the full Counting rule off its selected branch. -/
theorem nextPaintP_D_eq_full {τ : PBP} (hg : τ.γ = .D) (hn : ¬τ.has23_D) (i j : ℕ) :
    τ.nextPaintP i j = τ.fullDescentPaintL_DC i j := by
  have he : (¬τ.has23_D ∧ τ.r2_eq_r3_D ∧ τ.P.paint (τ.P.shape.colLen 1 - 1) 1 = .c ∧
      ∀ k, τ.P.shape.colLen 1 - 1 ≤ k → k < τ.P.shape.colLen 0 →
        τ.P.paint k 0 = .r ∨ τ.P.paint k 0 = .d) ↔ τ.correctD := by
    rw [correctD_interval]
    unfold r2_eq_r3_D
    by_cases hm : τ.P.shape.colLen 1 = τ.Q.shape.colLen 0 + 1
    · simp only [hn,hm,Nat.add_sub_cancel]; grind
    · simp [hm]
  have hl := Nat.add_sub_of_le (dotScolLen_le_colLen τ.P τ.mono_P 1)
  simp only [nextPaintP,hg,fullDescentPaintL_DC,hl,hn]
  split_ifs <;> grind

def endpointTail (τ : PBP) : List DRCSymbol :=
  if τ.endpointD then .c :: τ.excessD.tail else τ.excessD

/-- The old descent, tested on both shapes and every cell. -/
def EndpointDescent (τ υ : PBP) : Prop :=
  τ.γ = .D ∧ υ.γ = .C ∧ υ.P.shape = τ.P.shape.shiftLeft ∧ υ.Q.shape = τ.Q.shape ∧
  (∀ z ∈ υ.P.shape.cells, υ.P.paint z.1 z.2 =
    if τ.endpointD ∧ z.1 = τ.P.shape.colLen 1 - 1 ∧ z.2 = 0 then .r
    else τ.descentPaintL_DC z.1 z.2) ∧
  (∀ z ∈ υ.Q.shape.cells, υ.Q.paint z.1 z.2 = τ.descentPaintR_DC z.1 z.2)

end PBP

namespace DualPart

private def column31 := YoungDiagram.ofColLens [3,1] (by decide)
private def emptyRight := PaintedYoungDiagram.onShape ⊥ fun _ _ ↦ .dot
private def t₁ := PBP.ofLegal .D (.onShape column31 fun i j ↦
  if j = 1 then .c else if i = 0 then .r else if i = 1 then .c else .d) emptyRight
  (by decide +kernel)
private def t₂ := PBP.ofLegal .D (.onShape column31 fun i j ↦
  if j = 1 then .r else if i = 0 then .s else if i = 1 then .r else .d) emptyRight
  (by decide +kernel)
private def u := PBP.ofLegal .C (.onShape column31.shiftLeft fun _ _ ↦ .r)
  emptyRight (by decide +kernel)
private def v := PBP.ofLegal .C (.onShape column31.shiftLeft fun _ _ ↦ .c)
  emptyRight (by decide +kernel)
private def uD := PBP.ofLegal .D u.P emptyRight (by decide +kernel)
private def vD := PBP.ofLegal .D v.P emptyRight (by decide +kernel)
private def baseC := PBP.ofLegal .C emptyRight emptyRight (by decide +kernel)

private theorem hu : u.IsDescent uD := by
  refine ⟨rfl,rfl,?_,?_,fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim⟩
  · change (⊥ : YoungDiagram) = YoungDiagram.shiftLeft ⊥
    ext ⟨i,j⟩
    simp [YoungDiagram.mem_shiftLeft]
  · have h : ∀ z ∈ uD.P.shape.cells, uD.P.paint z.1 z.2 = u.nextPaintP z.1 z.2 := by
      simp only [PBP.nextPaintP,PBP.descentPaintL_CD,YoungDiagram.colLen_eq_card]
      decide +kernel
    exact fun i j hm ↦ h _ hm

private theorem hv : v.IsDescent vD := by
  refine ⟨rfl,rfl,hu.shapeQ,?_,fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim⟩
  have h : ∀ z ∈ vD.P.shape.cells, vD.P.paint z.1 z.2 = v.nextPaintP z.1 z.2 := by
    simp only [PBP.nextPaintP,PBP.descentPaintL_CD,YoungDiagram.colLen_eq_card]
    decide +kernel
  exact fun i j hm ↦ h _ hm

private theorem huD : uD.IsDescent baseC := by
  refine ⟨rfl,?_,rfl,fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim,
    fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim⟩
  change (⊥ : YoungDiagram) = column31.shiftLeft.shiftLeft
  have he : (⊥ : YoungDiagram).cells = column31.shiftLeft.shiftLeft.cells := by decide +kernel
  ext ⟨i,j⟩
  exact Iff.of_eq (congrArg (fun s : Finset (ℕ × ℕ) ↦ (i,j) ∈ s) he)

private theorem hvD : vD.IsDescent baseC :=
  ⟨rfl,huD.shapeP,rfl,fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim,
    fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim⟩

private theorem h₁ : t₁.IsDescent v := by
  refine ⟨rfl,rfl,rfl,?_,fun i j h ↦ (YoungDiagram.notMem_bot _ h).elim⟩
  have h : ∀ z ∈ v.P.shape.cells, v.P.paint z.1 z.2 = t₁.nextPaintP z.1 z.2 := by
    simp only [PBP.nextPaintP,PBP.correctD,YoungDiagram.colLen_eq_card]
    decide +kernel
  exact fun i j hm ↦ h _ hm

private theorem h₂ : t₂.IsDescent u := by
  refine ⟨rfl,rfl,rfl,?_,fun i j h ↦ (YoungDiagram.notMem_bot _ h).elim⟩
  have h : ∀ z ∈ u.P.shape.cells, u.P.paint z.1 z.2 = t₂.nextPaintP z.1 z.2 := by
    simp only [PBP.nextPaintP,PBP.correctD,YoungDiagram.colLen_eq_card]
    decide +kernel
  exact fun i j hm ↦ h _ hm

set_option maxHeartbeats 1000000 in
/-- Collision in (3.14) under the endpoint rule, with both actual corrected
outputs. The old first tail also violates column uniqueness for c. -/
theorem endpointD_collision :
    ∃ τ σ υ : PBP, (τ,∅) ∈ extended [5,1,1,1] .D ∧ (σ,∅) ∈ extended [5,1,1,1] .D ∧
      τ ≠ σ ∧ τ.signature = (5,3) ∧ σ.signature = (5,3) ∧ τ.epsilon = 0 ∧ σ.epsilon = 0 ∧
      τ.EndpointDescent υ ∧ σ.EndpointDescent υ ∧ τ.endpointTail = [.c,.c,.d] ∧
      τ.paperTailSymbols = [.r,.c,.d] ∧ σ.paperTailSymbols = [.s,.r,.d] ∧
      τ.descended ≠ σ.descended ∧
      τ.computeAC ∅ = some [(1,[(4,1),(0,0),(0,1)])] ∧
      σ.computeAC ∅ = some [(1,[(3,2),(0,0),(1,0)])] := by
  refine ⟨t₁,t₂,u,?_,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine (mem_extended _ _ _ _).mpr
      ⟨by simp [PPSet.IsPrimitiveFor,PPSet.HasPair],rfl,?_,?_⟩ <;>
      simp only [shapes,regular,List.mergeSort_eq_insertionSort] <;> rfl
  · refine (mem_extended _ _ _ _).mpr
      ⟨by simp [PPSet.IsPrimitiveFor,PPSet.HasPair],rfl,?_,?_⟩ <;>
      simp only [shapes,regular,List.mergeSort_eq_insertionSort] <;> rfl
  · exact fun h ↦ (by decide +kernel : t₁.P.paint 0 0 ≠ t₂.P.paint 0 0)
      (congrArg (fun τ : PBP ↦ τ.P.paint 0 0) h)
  · unfold PBP.EndpointDescent
    refine ⟨rfl,rfl,rfl,rfl,?_,by decide +kernel⟩
    simp only [PBP.endpointD,YoungDiagram.colLen_eq_card]
    decide +kernel
  · unfold PBP.EndpointDescent
    refine ⟨rfl,rfl,rfl,rfl,?_,by decide +kernel⟩
    simp only [PBP.endpointD,YoungDiagram.colLen_eq_card]
    decide +kernel
  · simp only [PBP.endpointTail,PBP.endpointD,PBP.excessD,PBP.tailLen_D,YoungDiagram.colLen_eq_card]
    decide +kernel
  · simp only [PBP.paperTailSymbols,PBP.correctD,PBP.excessD,PBP.tailLen_D,YoungDiagram.colLen_eq_card]
    decide +kernel
  · simp only [PBP.paperTailSymbols,PBP.correctD,PBP.excessD,PBP.tailLen_D,YoungDiagram.colLen_eq_card]
    decide +kernel
  · rw [t₁.isDescent_descended.unique h₁,t₂.isDescent_descended.unique h₂]
    exact fun h ↦ (by decide +kernel : v.P.paint 0 0 ≠ u.P.paint 0 0)
      (congrArg (fun τ : PBP ↦ τ.P.paint 0 0) h)
  · exact (PBP.computeAC_spec _ _ _).mpr ⟨baseC,[t₁,v,vD],by decide +kernel,rfl,
      ⟨h₁,hv,hvD,rfl,rfl⟩,by decide +kernel⟩
  · exact (PBP.computeAC_spec _ _ _).mpr ⟨baseC,[t₂,u,uD],by decide +kernel,rfl,
      ⟨h₂,hu,huD,rfl,rfl⟩,by decide +kernel⟩

end DualPart
