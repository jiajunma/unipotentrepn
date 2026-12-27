import CombUnipotent.CountingProof.LegacyPacked
import CombUnipotent.CountingProof.ADescent
import CombUnipotent.CountingProof.SelectedTag

/-!
# The direct C and M calls to standalone.descent in Counting §10.4

Neither branch reads the optional selection. For the selected first pair
the retained side is too tall by half the difference of the first two
rows. The inverse first-pair change in build_pbp_bijection corrects this.
-/

noncomputable section
namespace BMSZ.Construction.LegacySelection
open DualPart DualPart.Counting BMSZ.Orbit
open BMSZ.Counting.LegacyFill BMSZ.Counting.LegacyTwist

variable {dp : DualPart} {w : PPSet} {b : Bool} {x : ℕ} {τ : PBP}

namespace CM

private theorem naive_eq (ht : τ.γ = cmLabel b) : τ.naive = τ.descended := by
  apply PBP.IsDescent.unique _ τ.isDescent_descended
  apply PBP.naive_descent <;> cases b <;> simp [ht,cmLabel]

variable (hg : GoodParity dp (cmLabel b)) (hw : w ∈ selections dp (cmLabel b))
  (t : Paintings dp (cmLabel b) w)

/-- Preprocessing followed by naive descent, including the returned label. -/
theorem prepared : (undoCM hg hw t).val.naive = cmDescend hg hw t :=
  naive_eq (undoCM hg hw t).property.1

/-- With no first-pair selection the direct call already gives the full descent. -/
theorem absent (hz : 0 ∉ w) : t.val.naive = cmDescend hg hw t := by
  rw [← prepared,undoCM_of_absent hg hw hz]

/-- Exact excess height in column j of the diagram whose first column is retained. -/
def excess (dp : DualPart) (w : PPSet) (j : ℕ) : ℕ :=
  if j = 0 ∧ 0 ∈ w then (row dp 1 - row dp 2) / 2 else 0

include hw in
theorem excess_pos (hz : 0 ∈ w) : 0 < excess dp w 0 := by
  have h := (mem_primitivePairs _ _ _).mp (Finset.mem_powerset.mp hw hz)
  cases b <;> simp [cmLabel,RootType.pairStart,excess,hz] at h ⊢ <;> omega

private theorem kept (j : ℕ) :
    let u := undoCM hg hw t
    (if b then t.val.Q.shape else t.val.P.shape).colLen j =
      (if b then u.val.Q.shape else u.val.P.shape).colLen j + excess dp w j := by
  dsimp only
  rw [t.property.2.1,t.property.2.2,(undoCM hg hw t).property.2.1,(undoCM hg hw t).property.2.2]
  by_cases hj : j = 0
  · subst j
    by_cases hz : 0 ∈ w
    · have h := (mem_primitivePairs _ _ _).mp (Finset.mem_powerset.mp hw hz)
      have hu := shapes_pair dp (cmLabel b) w 0
      have hv := shapes_pair dp (cmLabel b) (w.erase 0) 0
      cases b <;>
        simp [cmLabel,leftSlot,rightSlot,pairHeights,RootType.pairStart,oddRows,hz,excess]
          at h hu hv ⊢ <;> omega
    · simp [excess,hz]
  have hr := shapes_pair_congr dp (cmLabel b) (u := w) (v := w.erase 0) (k := j) (by simp [hj])
  cases b <;> simp [excess,hj] <;> first | exact hr.1 | exact hr.2

/-- Every column of both diagrams, with the exact error on the retained side. -/
theorem heights (j : ℕ) :
    t.val.naive.P.shape.colLen j =
      (cmDescend hg hw t).P.shape.colLen j + (if b then 0 else excess dp w j) ∧
    t.val.naive.Q.shape.colLen j =
      (cmDescend hg hw t).Q.shape.colLen j + (if b then excess dp w j else 0) := by
  have hk := kept hg hw t j
  have hr := shapes_pair_congr dp (cmLabel b) (u := w) (v := w.erase 0) (k := j+1) (by simp)
  rw [← prepared]
  simp only [PBP.naive_P,PBP.naive_Q,PBP.nextShapeP,PBP.nextShapeQ,
    t.property.1,t.property.2.1,t.property.2.2,(undoCM hg hw t).property.1,
    (undoCM hg hw t).property.2.1,(undoCM hg hw t).property.2.2] at hk ⊢
  cases b <;> simp [cmLabel,PBP.descentSide,YoungDiagram.colLen_shiftLeft] at hk ⊢
  · exact ⟨hk,hr.2⟩
  · exact ⟨hr.1,hk⟩

theorem shapes_iff :
    (t.val.naive.P.shape = (cmDescend hg hw t).P.shape ∧
      t.val.naive.Q.shape = (cmDescend hg hw t).Q.shape) ↔ 0 ∉ w := by
  constructor
  · rintro ⟨hp,hq⟩ hz
    have he := heights hg hw t 0
    rw [hp,hq] at he
    have hs := excess_pos hw hz
    cases b <;> simp at he <;> omega
  · intro hz
    rw [absent hg hw t hz]
    exact ⟨rfl,rfl⟩

theorem direct_iff : t.val.naive = cmDescend hg hw t ↔ 0 ∉ w := by
  refine ⟨fun h ↦ (shapes_iff hg hw t).mp ?_,absent hg hw t⟩
  rw [h]
  exact ⟨rfl,rfl⟩

theorem target_iff (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) (t : Paintings (x :: dp) (cmLabel b) w) :
    t.val.naive ∈ bdList dp b w.descendCM ↔ 0 ∉ w := by
  have hc := (cmDescend_mem h hw t).1
  constructor
  · intro ha
    obtain ⟨h₁,h₂⟩ := mem_bdList.mp ha
    obtain ⟨h₃,h₄⟩ := mem_bdList.mp hc
    obtain ⟨_,hp,hq⟩ := (mem_atSelection _ _ _ _).mp h₂
    obtain ⟨_,hu,hv⟩ := (mem_atSelection _ _ _ _).mp h₄
    apply (shapes_iff h.parity hw t).mp
    rw [hp,hq,hu,hv,shapes_of_ordinary (h₁.trans h₃.symm)]
    exact ⟨rfl,rfl⟩
  · intro hz
    rw [absent h.parity hw t hz]
    exact hc

end CM

/-! ## The four column operations in naive_descent -/

/-- The two occurrence counts used by _count_ds. -/
def lowCount (a : Word) : ℕ := a.count .dot + a.count .s

theorem lowCount_eq {D : PaintedYoungDiagram} (hm : D.layerMonotone) (j : ℕ) :
    lowCount (column D j) = PBP.dotScolLen D j := by
  have h (m : ℕ) (hl : m ≤ D.shape.colLen j) :
      lowCount ((column D j).take m) = min m (PBP.dotScolLen D j) := by
    induction m with
    | zero => simp [lowCount]
    | succ m ih =>
      have he := ih (by omega)
      have ha : (m,j) ∈ D.shape := YoungDiagram.mem_iff_lt_colLen.mpr hl
      have hb := (PBP.Redistribute.low (i := m) (j := j) hm).trans (and_iff_right ha)
      rw [take_snoc hl]
      unfold lowCount at he ⊢
      cases hc : D.paint m j <;>
        simp [hc,DRCSymbol.layerOrd,List.count_append] at hb ⊢ <;> omega
  have he := h (column D j).length (by simp)
  rw [List.take_length,column_length,min_eq_right (PBP.dotScolLen_le_colLen D hm j)] at he
  exact he

/-- The new prefix of dots and s's followed by the original higher letters. -/
def replaceLow (a : Word) (u v : ℕ) : Word :=
  (List.replicate u .dot ++ List.replicate (v-u) .s) ++ a.drop v

private theorem replaceLow_eq {D E : PaintedYoungDiagram} {j k u v : ℕ}
    (ha : u ≤ v) (hb : v ≤ D.shape.colLen j) (he : E.shape.colLen k = D.shape.colLen j)
    (hp : ∀ i, E.paint i k = if i < u then .dot else if i < v then .s else D.paint i j) :
    replaceLow (column D j) u v = column E k := by
  have hlen : (List.replicate u DRCSymbol.dot ++ List.replicate (v-u) DRCSymbol.s).length = v := by
    simp; omega
  unfold replaceLow
  apply List.ext_getElem
  · rw [List.length_append,hlen,List.length_drop,column_length,column_length,he]
    omega
  intro i hi hi'
  rw [column_get,hp]
  by_cases hu : i < u
  · rw [List.getElem_append_left (by omega),List.getElem_append_left (by simp [hu]),
      List.getElem_replicate,ite_eq_left hu]
  by_cases hv : i < v
  · rw [List.getElem_append_left (by omega),List.getElem_append_right (by simp; omega),
      List.getElem_replicate,ite_eq_right hu,ite_eq_left hv]
  rw [List.getElem_append_right (by omega),List.getElem_drop,column_get,
    ite_eq_right hu,ite_eq_right hv,hlen,Nat.add_sub_of_le (by omega)]

open PBP.Redistribute

/-- On the side shifted left, all low letters become dots. -/
def lowerWord (a : Word) : Word := List.replicate (lowCount a) .dot ++ a.drop (lowCount a)

private theorem lowerWord_eq {U : PaintedYoungDiagram} (hm : U.layerMonotone) (j : ℕ) :
    lowerWord (column U (j+1)) = column (crop U) j := by
  have h := replaceLow_eq (E := crop U) (k := j) le_rfl
    (PBP.dotScolLen_le_colLen U hm (j+1)) (YoungDiagram.colLen_shiftLeft U.shape j)
    (fun i ↦ by simp [crop]; split <;> simp_all)
  simpa [replaceLow,lowerWord,lowCount_eq hm] using h

private theorem refill_eq {U V : PaintedYoungDiagram} (h : Source U V) (j : ℕ) :
    replaceLow (column V j) (lowCount (column U (j+1))) (lowCount (column V j)) =
      column (refill U V h.other) j := by
  rw [lowCount_eq h.mono,lowCount_eq h.other]
  have he : PBP.dotScolLen U (j+1) ≤ PBP.dotScolLen V j := by
    by_contra! hl
    obtain ⟨hi,hd⟩ := h.left_dot hl
    exact lt_irrefl _ ((low h.other).mpr ⟨hi,by rw [hd]; decide⟩)
  exact replaceLow_eq he (PBP.dotScolLen_le_colLen V h.other j) rfl (fun _ ↦ rfl)

/-- The four string routines after removing the appropriate first column.
Missing words have length zero, as in zip_longest. -/
def fill (γ : RootType) (a : Columns × Columns) : Columns × Columns :=
  match γ with
  | .Bplus | .Bminus =>
      (fun j ↦ replaceLow (a.1 j) (lowCount (a.2 (j+1))) (lowCount (a.1 j)),
       fun j ↦ lowerWord (a.2 (j+1)))
  | .C =>
      (fun j ↦ replaceLow (a.1 j) (a.2 (j+1)).length (lowCount (a.1 j)),
       fun j ↦ List.replicate (a.2 (j+1)).length .dot)
  | .D =>
      (fun j ↦ lowerWord (a.1 (j+1)),
       fun j ↦
         let u := lowCount (a.1 (j+1))
         List.replicate u .dot ++ List.replicate ((a.2 j).length-u) .s)
  | .M =>
      (fun j ↦ lowerWord (a.1 (j+1)),
       fun j ↦ replaceLow (a.2 j) (lowCount (a.1 (j+1))) (lowCount (a.2 j)))

theorem fill_eq (τ : PBP) : fill τ.γ (read τ) = read τ.naive := by
  cases h : τ.γ with
  | C =>
    have hs : PBP.descentSide τ.γ = .R := by rw [h]; rfl
    rw [PBP.naive_R τ hs]
    apply Prod.ext <;> funext j
    · simpa only [fill,BMSZ.Counting.LegacyTwist.read,PBP.shiftQ,
        lowCount_eq τ.mono_Q,τ.Q_low_col (.inl h),column_length]
        using refill_eq (τ.sourceR hs) j
    · simpa [fill,BMSZ.Counting.LegacyTwist.read,PBP.shiftQ,
        lowerWord,lowCount_eq τ.mono_Q,τ.Q_low_col (.inl h),List.drop_eq_nil_of_le]
        using lowerWord_eq τ.mono_Q j
  | D =>
    have hs : PBP.descentSide τ.γ = .L := by rw [h]; rfl
    rw [PBP.naive_L τ hs]
    apply Prod.ext <;> funext j
    · exact lowerWord_eq τ.mono_P j
    · simpa [fill,BMSZ.Counting.LegacyTwist.read,PBP.shiftP,
        replaceLow,lowCount_eq τ.mono_Q,τ.Q_low_col (.inr h),List.drop_eq_nil_of_le]
        using refill_eq (τ.sourceL hs) j
  | M =>
    have hs : PBP.descentSide τ.γ = .L := by rw [h]; rfl
    rw [PBP.naive_L τ hs]
    exact Prod.ext (funext (lowerWord_eq τ.mono_P)) (funext (refill_eq (τ.sourceL hs)))
  | Bplus | Bminus =>
    have hs : PBP.descentSide τ.γ = .R := by rw [h]; rfl
    rw [PBP.naive_R τ hs]
    exact Prod.ext (funext (refill_eq (τ.sourceR hs))) (funext (lowerWord_eq τ.mono_Q))

/-- The returned tag in naive_descent is read before removal of the first column. -/
def tag (γ : RootType) (a : Columns × Columns) : RootType :=
  match γ with
  | .Bplus | .Bminus => .M
  | .C => .D
  | .D => .C
  | .M => if .c ∈ a.1 0 then .Bminus else .Bplus

theorem tag_eq (τ : PBP) : tag τ.γ (read τ) = τ.naive.γ := by
  cases h : τ.γ with
  | M =>
    have hh : .c ∈ (read τ).1 0 ↔ firstHas τ.P .c := by
      simp [BMSZ.Counting.LegacyTwist.read,BMSZ.Counting.LegacyFill.column,
        firstHas,YoungDiagram.mem_iff_lt_colLen]
    rw [tag,CM.naive_eq (b := true) h]
    split
    · exact ((naiveM_tag h).1.mpr (hh.mp ‹_›)).symm
    · exact ((naiveM_tag h).2.mpr (mt hh.mpr ‹_›)).symm
  | _ => simp [tag,PBP.nextType,PBP.descentType,h]

/-! ## Finite tuples, including the empty sides of the two diagrams -/

abbrev Tuples := List Word × List Word

def unpack (a : Tuples) : Columns × Columns :=
  (fun j ↦ a.1.getD j [],fun j ↦ a.2.getD j [])

theorem unpack_eq (τ : PBP) : unpack (packed τ) = read τ :=
  Prod.ext (funext (tuple_column τ.P)) (funext (tuple_column τ.Q))

/-- Number of pairs visited by zip_longest after deletion of one column. -/
def zipWidth (γ : RootType) (a : Tuples) : ℕ :=
  if PBP.descentSide γ = .L then max (a.1.length - 1) a.2.length
  else max a.1.length (a.2.length - 1)

theorem zipWidth_eq (τ : PBP) :
    zipWidth τ.γ (packed τ) = max (τ.naive.P.shape.rowLen 0) (τ.naive.Q.shape.rowLen 0) := by
  cases h : PBP.descentSide τ.γ <;>
    simp [zipWidth,packed,PBP.nextShapeP,PBP.nextShapeQ,h,BMSZ.TypeA.shift_width]

def fillPacked (γ : RootType) (a : Tuples) : Tuples :=
  let r := fill γ (unpack a)
  (reg (zipWidth γ a) r.1,reg (zipWidth γ a) r.2)

/-- The finite words output by all four redistribution routines after reg_drc. -/
theorem fill_packed_eq (τ : PBP) : fillPacked τ.γ (packed τ) = packed τ.naive := by
  unfold fillPacked
  rw [unpack_eq,fill_eq,zipWidth_eq]
  exact Prod.ext (reg_eq τ.naive.P _ (le_max_left _ _)) (reg_eq τ.naive.Q _ (le_max_right _ _))

/-- Return order in the program is diagram pair first and tag last. -/
def runNaive (γ : RootType) (a : Tuples) : Tuples × RootType :=
  (fillPacked γ a,tag γ (unpack a))

theorem runNaive_eq (τ : PBP) : runNaive τ.γ (packed τ) = (packed τ.naive,τ.naive.γ) := by
  rw [runNaive,unpack_eq,fill_packed_eq,tag_eq]

/-- Filtering empty columns once more, as at the end of descent. -/
def regPacked (a : Tuples) : Tuples :=
  (a.1.filter (· != []),a.2.filter (· != []))

theorem regPacked_fillPacked (γ : RootType) (a : Tuples) :
    regPacked (fillPacked γ a) = fillPacked γ a := by
  simp [regPacked,fillPacked,reg,List.filter_filter]

namespace CM

/-- Both branches of descent pass through the optional argument unused. -/
def run (b : Bool) (a : Tuples) (_wp : Option PPSet) : Tuples × RootType :=
  let r := runNaive (cmLabel b) a
  (regPacked r.1,r.2)

theorem run_eq (b : Bool) (a : Tuples) (wp : Option PPSet) :
    run b a wp = runNaive (cmLabel b) a := by
  simp [run,runNaive,regPacked_fillPacked]

/-- The finite inverse change used before a C or M descent in the lookup. -/
def prepare (b : Bool) (w : PPSet) (a : Tuples) : Tuples :=
  if 0 ∈ w then
    let u := (if b then twistM else twistC) (unpack a)
    (reg (max (if b then 1 else 2) a.1.length) u.1,reg (max 1 a.2.length) u.2)
  else a

variable (hg : GoodParity dp (cmLabel b)) (hw : w ∈ selections dp (cmLabel b))
  (t : Paintings dp (cmLabel b) w)

theorem prepare_eq : prepare b w (packed t.val) = packed (undoCM hg hw t).val := by
  unfold prepare
  by_cases hz : 0 ∈ w
  · rw [ite_eq_left hz,unpack_eq,undoCM_packed hg hw hz t]
    simp [packed]
  · rw [ite_eq_right hz,undoCM_of_absent hg hw hz]

/-- With preprocessing, both tuples and the tag agree for every selection. -/
theorem run_prepared (wp : Option PPSet) :
    run b (prepare b w (packed t.val)) wp =
      (packed (cmDescend hg hw t),(cmDescend hg hw t).γ) := by
  rw [run_eq,prepare_eq hg hw t,← prepared]
  simpa only [(undoCM hg hw t).property.1] using runNaive_eq (undoCM hg hw t).val

/-- The unmodified direct call is right exactly when the first pair is absent. -/
theorem run_direct_iff (wp : Option PPSet) :
    run b (packed t.val) wp =
      (packed (cmDescend hg hw t),(cmDescend hg hw t).γ) ↔ 0 ∉ w := by
  have h : runNaive (cmLabel b) (packed t.val) = (packed t.val.naive,t.val.naive.γ) :=
    by simpa only [t.property.1] using runNaive_eq t.val
  rw [run_eq,h,← direct_iff hg hw t]
  constructor
  · intro he
    exact (packed_eq_iff_of_label (Prod.mk.inj he).2).mp (Prod.mk.inj he).1
  · intro he
    rw [he]

/-- Pointwise agreement on the whole grid, including missing columns and rows. -/
theorem run_cells (wp : Option PPSet) (i j : ℕ) :
    let a := run b (prepare b w (packed t.val)) wp
    let z := cmDescend hg hw t
    ((a.1.1.getD j []).getD i .dot,(a.1.2.getD j []).getD i .dot,a.2) =
      (z.P.paint i j,z.Q.paint i j,z.γ) := by
  rw [run_prepared hg hw t,packed_tuple]
  simp only [tuple_paint]

end CM

end BMSZ.Construction.LegacySelection
