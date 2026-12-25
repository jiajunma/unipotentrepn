import CombUnipotent.MYD.FixedForm

/-! # Three consecutive ties and the scope of Lemma 11.10 -/

namespace DualPart.EqualRows

private def strip := YoungDiagram.ofColLens [1,1,1] (by decide)
private def q := PaintedYoungDiagram.onShape ⊥ fun _ _ ↦ .dot
private def rdd := PBP.ofLegal .D (.onShape strip fun _ j ↦ if j = 0 then .r else .d) q
  (by decide +kernel)
private def rcd := PBP.ofLegal .D (.onShape strip fun _ j ↦
  if j = 0 then .r else if j = 1 then .c else .d) q (by decide +kernel)

private def ddC := PBP.ofLegal .C (.onShape strip.shiftLeft fun _ _ ↦ .d) q
  (by decide +kernel)
private def rdC := PBP.ofLegal .C (.onShape strip.shiftLeft fun _ j ↦
  if j = 0 then .r else .d) q (by decide +kernel)
private def dd := PBP.ofLegal .D ddC.P q (by decide +kernel)
private def rd := PBP.ofLegal .D rdC.P q (by decide +kernel)
private def dC := PBP.ofLegal .C (.onShape strip.shiftLeft.shiftLeft fun _ _ ↦ .d) q
  (by decide +kernel)
private def d := PBP.ofLegal .D dC.P q (by decide +kernel)
private def base := PBP.ofLegal .C q q (by decide +kernel)

private theorem d_base : d.IsDescent base := by
  refine ⟨rfl,?_,rfl,fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim,
    fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim⟩
  change (⊥ : YoungDiagram) = strip.shiftLeft.shiftLeft.shiftLeft
  have he : (⊥ : YoungDiagram).cells = strip.shiftLeft.shiftLeft.shiftLeft.cells := by decide +kernel
  ext ⟨i,j⟩
  exact Iff.of_eq (congrArg (fun s : Finset (ℕ × ℕ) ↦ (i,j) ∈ s) he)

private theorem c_d : dC.IsDescent d := by
  refine ⟨rfl,rfl,?_,?_,fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim⟩
  · change (⊥ : YoungDiagram) = YoungDiagram.shiftLeft ⊥
    ext ⟨i,j⟩
    simp [YoungDiagram.mem_shiftLeft]
  · have h : ∀ z ∈ d.P.shape.cells, d.P.paint z.1 z.2 = dC.nextPaintP z.1 z.2 := by
      simp only [PBP.nextPaintP,PBP.descentPaintL_CD,YoungDiagram.colLen_eq_card]
      decide +kernel
    exact fun i j hm ↦ h _ hm

private theorem dd_c : dd.IsDescent dC := by
  refine ⟨rfl,rfl,rfl,?_,fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim⟩
  have h : ∀ z ∈ dC.P.shape.cells, dC.P.paint z.1 z.2 = dd.nextPaintP z.1 z.2 := by
    simp only [PBP.nextPaintP,PBP.correctD,YoungDiagram.colLen_eq_card]
    decide +kernel
  exact fun i j hm ↦ h _ hm

private theorem rd_c : rd.IsDescent dC := by
  refine ⟨rfl,rfl,rfl,?_,fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim⟩
  have h : ∀ z ∈ dC.P.shape.cells, dC.P.paint z.1 z.2 = rd.nextPaintP z.1 z.2 := by
    simp only [PBP.nextPaintP,PBP.correctD,YoungDiagram.colLen_eq_card]
    decide +kernel
  exact fun i j hm ↦ h _ hm

private theorem c_dd : ddC.IsDescent dd := by
  refine ⟨rfl,rfl,c_d.shapeQ,?_,fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim⟩
  have h : ∀ z ∈ dd.P.shape.cells, dd.P.paint z.1 z.2 = ddC.nextPaintP z.1 z.2 := by
    simp only [PBP.nextPaintP,PBP.descentPaintL_CD,YoungDiagram.colLen_eq_card]
    decide +kernel
  exact fun i j hm ↦ h _ hm

private theorem c_rd : rdC.IsDescent rd := by
  refine ⟨rfl,rfl,c_d.shapeQ,?_,fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim⟩
  have h : ∀ z ∈ rd.P.shape.cells, rd.P.paint z.1 z.2 = rdC.nextPaintP z.1 z.2 := by
    simp only [PBP.nextPaintP,PBP.descentPaintL_CD,YoungDiagram.colLen_eq_card]
    decide +kernel
  exact fun i j hm ↦ h _ hm

private theorem rdd_c : rdd.IsDescent ddC := by
  refine ⟨rfl,rfl,rfl,?_,fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim⟩
  have h : ∀ z ∈ ddC.P.shape.cells, ddC.P.paint z.1 z.2 = rdd.nextPaintP z.1 z.2 := by
    simp only [PBP.nextPaintP,PBP.correctD,YoungDiagram.colLen_eq_card]
    decide +kernel
  exact fun i j hm ↦ h _ hm

private theorem rcd_c : rcd.IsDescent rdC := by
  refine ⟨rfl,rfl,rfl,?_,fun _ _ h ↦ (YoungDiagram.notMem_bot _ h).elim⟩
  have h : ∀ z ∈ rdC.P.shape.cells, rdC.P.paint z.1 z.2 = rcd.nextPaintP z.1 z.2 := by
    simp only [PBP.nextPaintP,PBP.correctD,YoungDiagram.colLen_eq_card]
    decide +kernel
  exact fun i j hm ↦ h _ hm

def common : ACResult := [(1,[(1,0),(0,0),(0,0),(0,0),(1,0)])]

set_option maxHeartbeats 1000000 in
private theorem rdd_out : rdd.cycle ∅ = common := by
  apply Option.some.inj
  rw [← PBP.computeAC_eq]
  exact (PBP.computeAC_spec _ _ _).mpr ⟨base,[rdd,ddC,dd,dC,d],by decide +kernel,rfl,
    ⟨rdd_c,c_dd,dd_c,c_d,d_base,rfl,rfl⟩,by decide +kernel⟩

set_option maxHeartbeats 1000000 in
private theorem rcd_out : rcd.cycle ∅ = common := by
  apply Option.some.inj
  rw [← PBP.computeAC_eq]
  exact (PBP.computeAC_spec _ _ _).mpr ⟨base,[rcd,rdC,rd,dC,d],by decide +kernel,rfl,
    ⟨rcd_c,c_rd,rd_c,c_d,d_base,rfl,rfl⟩,by decide +kernel⟩

theorem collision :
    ∃ τ σ : PBP, (τ,∅) ∈ extended [1,1,1,1,1,1] .D ∧ (σ,∅) ∈ extended [1,1,1,1,1,1] .D ∧
      τ.signature = (4,2) ∧ σ.signature = (4,2) ∧ τ.epsilon = 1 ∧ σ.epsilon = 1 ∧
      τ.paperTailSignature = (2,0) ∧ σ.paperTailSignature = (1,1) ∧
      τ.cycle ∅ = common ∧ σ.cycle ∅ = common ∧
      (τ.cycle ∅).truncPlus.realize = (σ.cycle ∅).truncPlus.realize ∧
      (τ.cycle ∅).truncPlus.realize ≠ 0 := by
  refine ⟨rdd,rcd,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    ?_,?_,rdd_out,rcd_out,by rw [rdd_out,rcd_out],?_⟩
  · refine (mem_extended _ _ _ _).mpr
      ⟨by simp [PPSet.IsPrimitiveFor,PPSet.HasPair],rfl,?_,?_⟩ <;>
      simp only [shapes,regular,List.mergeSort_eq_insertionSort] <;> rfl
  · refine (mem_extended _ _ _ _).mpr
      ⟨by simp [PPSet.IsPrimitiveFor,PPSet.HasPair],rfl,?_,?_⟩ <;>
      simp only [shapes,regular,List.mergeSort_eq_insertionSort] <;> rfl
  · simp only [PBP.paperTailSignature,PBP.paperTailSymbols,PBP.correctD,PBP.excessD,
      PBP.tailLen_D,YoungDiagram.colLen_eq_card]
    decide +kernel
  · simp only [PBP.paperTailSignature,PBP.paperTailSymbols,PBP.correctD,PBP.excessD,
      PBP.tailLen_D,YoungDiagram.colLen_eq_card]
    decide +kernel
  · rw [ACResult.realize_ne_zero (ACResult.UnitCoeffs.truncPlus (rdd.cycle_multiplicity ∅).1),rdd_out]
    decide +kernel

end DualPart.EqualRows
