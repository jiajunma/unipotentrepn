import CombUnipotent.MYD.TailColumn

/-! # Proposition 11.4 with an actual D column as the second component -/

namespace DualPart
open BMSZ.Orbit SignatureCounts

abbrev BDSet (dp : DualPart) (b : Bool) := {τ : PBP // τ ∈ bdList dp b ∅}

variable {dp : DualPart} {x y : ℕ} {b : Bool} {τ ρ : PBP}

/-- The map (11.6), implemented by the two checked descents and a sort. -/
def bdMap (h : OrbitInput (x :: y :: dp) (bdLabel b)) (t : BDSet (x :: y :: dp) b) :
    BDSet dp b × ColumnD ((x-y)/2) :=
  let u := t.val.isDescent_descended
  let v := t.val.descended.isDescent_descended
  (⟨_,bd_double h t.prop u v⟩,tailColumn t.val (bd_tail h t.prop) (bd_step_numbers h t.prop u v).1)

theorem bdMap_tail (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (t : BDSet (x :: y :: dp) b) :
    t.val.paperTailSymbols.Perm (bdMap h t).2.val.paperTailSymbols :=
  tailColumn_perm (bd_tail h t.prop)
    (bd_step_numbers h t.prop t.val.isDescent_descended t.val.descended.isDescent_descended).1

theorem bdMap_fst (h : OrbitInput (x :: y :: dp) (bdLabel b)) (t : BDSet (x :: y :: dp) b) :
    (bdMap h t).1.val = t.val.descended.descended := by simp only [bdMap]

theorem bdMap_snd_eq (h : OrbitInput (x :: y :: dp) (bdLabel b)) (t : BDSet (x :: y :: dp) b)
    (s : ColumnD ((x-y)/2)) (hp : t.val.paperTailSymbols.Perm s.val.paperTailSymbols) :
    (bdMap h t).2 = s :=
  tailColumn_eq (bd_tail h t.prop)
    (bd_step_numbers h t.prop t.val.isDescent_descended t.val.descended.isDescent_descended).1 s hp

theorem bdMap_inj (h : OrbitInput (x :: y :: dp) (bdLabel b)) :
    Function.Injective (bdMap h) := by
  intro t s he
  have hd : t.val.descended.descended = s.val.descended.descended := by
    rw [← bdMap_fst h t,he,bdMap_fst]
  have ht := bdMap_tail h t
  rw [he] at ht
  obtain ⟨a,ha⟩ := mem_bdSpecial.mp t.prop
  obtain ⟨d,hb⟩ := mem_bdSpecial.mp s.prop
  exact Subtype.ext (prop_11_4_injective ha hb (bd_orthogonal a) (a.trans d.symm)
    t.val.isDescent_descended t.val.descended.isDescent_descended s.val.isDescent_descended
    (by rw [hd]; exact s.val.descended.isDescent_descended) (ht.trans (bdMap_tail h s).symm))

theorem balanced_iff (ht : τ.HasTail) (hr : ρ.HasTail) :
    (∃ z, ρ.paperTailSymbol = some z ∧ τ.BalancedImage z) ↔
      tailClass ρ = .DD ∨ (tailClass ρ = .RC ∧ HasSC (tailClass τ) τ.tailExp) := by
  obtain ⟨z,hz⟩ := hr.symbol
  rw [ht.hasSC]
  cases z <;> simp [tailClass,hz,PBP.BalancedImage]

theorem bdMap_condition (h : OrbitInput (x :: y :: dp) (bdLabel b)) (r : BDSet dp b)
    (s : ColumnD ((x-y)/2)) (he : y = first dp) :
    (∃ z, r.val.paperTailSymbol = some z ∧ s.val.BalancedImage z) ↔
      tailClass r.val = .DD ∨
        (tailClass r.val = .RC ∧ HasSC (tailClass s.val) s.val.tailExp) := by
  refine balanced_iff (column_hasTail s) ?_
  have hpos := h.tail.head_pos
  cases dp with
  | nil => exact (hpos.ne' he).elim
  | cons _ _ => exact bd_tail (bd_rest h) r.prop

/-- At a strict step every pair is hit. At a tie this gives precisely (11.8). -/
theorem prop_11_4 (h : OrbitInput (x :: y :: dp) (bdLabel b)) :
    Function.Injective (bdMap h) ∧ ∀ (r : BDSet dp b) (s : ColumnD ((x-y)/2)),
      (r,s) ∈ Set.range (bdMap h) ↔
        (y = first dp → ∃ z, r.val.paperTailSymbol = some z ∧ s.val.BalancedImage z) := by
  refine ⟨bdMap_inj h,?_⟩
  intro r s
  constructor
  · rintro ⟨t,he⟩ hy
    have he₁ : t.val.descended.descended = r.val := by rw [← bdMap_fst h t,he]
    have he₂ : (bdMap h t).2 = s := congrArg Prod.snd he
    have hm := bdMap_tail h t
    rw [he₂] at hm
    have ht := bd_tail h t.prop
    obtain ⟨hs,hp⟩ := (ht.perm_iff (column_hasTail s)).mp hm
    have hx : t.val.tailExp = s.val.tailExp := by rw [PBP.tailExp,PBP.tailExp,hs]
    have hc := ht.same_class (column_hasTail s) hp hx
    have hu := bd_step_member h (mem_part.mpr ⟨t.prop,hc⟩)
    rw [record,hx,he₁,mem_candidates (Nat.succ_pos _)] at hu
    exact (bdMap_condition h r s hy).mpr (hu.2.2 (by simp [hy]))
  · intro hi
    obtain ⟨τ,⟨ht,hc,hu,hd⟩,_⟩ := (prop_11_4_coordinates (ρ := r.val) h).mpr
      ⟨column_spec s,r.prop,fun hy ↦ (bdMap_condition h r s hy).mp (hi hy)⟩
    refine ⟨⟨τ,ht⟩,Prod.ext (Subtype.ext ?_) ?_⟩
    · rw [bdMap_fst]; exact hd
    · exact bdMap_snd_eq h ⟨τ,ht⟩ s ((bd_tail h ht).perm_of_class (column_hasTail s) hc hu)

theorem bdMap_bijective (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hs : first dp < y) : Function.Bijective (bdMap h) := by
  refine ⟨(prop_11_4 h).1,?_⟩
  rintro ⟨r,s⟩
  exact ((prop_11_4 h).2 r s).mpr fun e ↦ (hs.ne' e).elim

theorem bd_second (h : OrbitInput (x :: y :: dp) (bdLabel b)) :
    second (bvCols (x :: y :: dp) (bdLabel b)) =
      if y = first dp then y else y-1 := by
  have hp := h.tail.head_pos
  have he : second (bvCols (x :: y :: dp) (bdLabel b)) = first (bvPairs (y :: dp)) := by
    cases b <;> rfl
  rw [he]
  cases dp with
  | nil =>
    simp only [bvPairs,first_nil]
    split_ifs <;> simp_all
  | cons z zs =>
    by_cases h : y = z <;> simp [bvPairs,h]

/-- Both signature identities (11.7) and (11.9), with the second
column taken from the BV calculation. -/
theorem prop_11_4_signature (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (t : BDSet (x :: y :: dp) b) :
    let z := second (bvCols (x :: y :: dp) (bdLabel b)) - if y = first dp then 1 else 0
    t.val.signature = combined z ((bdMap h t).2.val.signature,(bdMap h t).1.val) := by
  have hp := (PBP.HasTail.perm_iff (bd_tail h t.prop) (column_hasTail _)).mp (bdMap_tail h t)
  have hu : (bdMap h t).2.val.signature = t.val.tailExp := by
    rw [← (column_tail_info _).2.2,PBP.tailExp,PBP.tailExp,hp.1]
  have hz : second (bvCols (x :: y :: dp) (bdLabel b)) -
      (if y = first dp then 1 else 0) = y-1 := by
    rw [bd_second h]; split <;> omega
  dsimp only
  rw [hu,hz,bdMap_fst]
  exact (bd_step_numbers h t.prop t.val.isDescent_descended t.val.descended.isDescent_descended).2

end DualPart
