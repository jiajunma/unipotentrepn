import CombUnipotent.MYD.BDQuasiInjection

/-! # The single-column bases of the marked diagram bijection -/

namespace PBP
open SignatureCounts

theorem last_signed {τ : PBP} (ht : τ.HasTail) (hu : τ.descended.depth = 0)
    (w : PPSet) (e : Fin 2) :
    (τ.cycle w).pre e = [(1,[lemma_11_1_signed_first_entry
      τ.signature.1 τ.signature.2 τ.epsilon e])] := by
  have hs : τ.cycle w = [(1,[(↑τ.signature.1,
      if τ.epsilon = 1 then -(τ.signature.2 : ℤ) else ↑τ.signature.2)])] := by
    by_cases hn : τ.depth = 0
    · have hb : IsB τ.γ := by
        rcases ht with ⟨h,_⟩|⟨_,h⟩
        · exact h
        · have := empty_cols hn; omega
      have he : τ.epsilon = 1 := by
        have ha : τ.epsilon ≠ 0 := by
          rw [Ne,← ht.tailClass_d,tailClass,empty_tail_B hn hb]
          by_cases hg : τ.γ = .Bplus <;> simp only [hg,↓reduceIte] <;> decide
        omega
      have ha := empty_signature hn
      rw [τ.cycle_empty w hn,he]
      rcases hb with hg|hg <;> simp [hg,tag,Prod.ext_iff] at ha <;> rw [hg,ha.1,ha.2] <;> rfl
    · exact τ.isDescent_descended.single hn hu ht w
  rw [hs]
  fin_cases e
  · rfl
  · simp [ACResult.pre,ILS.innerPreTwist,ILS.twistBD,List.mapIdx_cons,ILS.twistBDRow,
      lemma_11_1_signed_first_entry]
    split <;> simp

end PBP

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD SignatureCounts
variable {dp : DualPart} {x y : ℕ} {b : Bool} {E : ILS}

/-- The internal induction keeps track of the missing determinant bit at D of size zero. -/
def HasBDPreimage (dp : DualPart) (b : Bool) (E : ILS) : Prop :=
  ∃ τ w e, BDParam dp b τ w ∧ (e = 1 → b = true ∨ dp ≠ []) ∧
    (τ.cycle w).pre e = [(1,E)]

theorem one_mark (h : E.length = 1) : E = [mark E] := by
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp h
  rfl

theorem single_signs (z : ℤ × ℤ) :
    ∃ (c : TailClass) (e : Fin 2), Range c (absPair z) ∧
      lemma_11_1_signed_first_entry z.1.natAbs z.2.natAbs (if c = .DD then 0 else 1) e = z := by
  obtain ⟨p,q⟩ := z
  by_cases hp : p = 0
  · exact ⟨.SS,if 0 < q then 1 else 0,by simp [Range,absPair,hp],
      by simp only [lemma_11_1_signed_first_entry,reduceCtorEq,↓reduceIte]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega⟩
  by_cases ha : (0 < p ∧ 0 < q) ∨ (p < 0 ∧ q < 0)
  · exact ⟨.DD,if p < 0 then 1 else 0,by simp only [Range,absPair]; constructor <;> omega,
      by simp only [lemma_11_1_signed_first_entry]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega⟩
  exact ⟨.RC,if p < 0 then 1 else 0,by simp only [Range,absPair]; omega,
    by simp only [lemma_11_1_signed_first_entry,reduceCtorEq,↓reduceIte]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega⟩

theorem preimage_one_B (h : OrbitInput dp (bdLabel true)) (hl : dp.length ≤ 1)
    (hd : IsDiagram dp (bdLabel true) E) : HasBDPreimage dp true E := by
  have hh : bvCols dp (bdLabel true) = [first dp + 1] ∧
      recurse true dp = singleB (first dp / 2) ∧ first dp % 2 = 0 := by
    cases dp with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons a dp =>
      obtain rfl : dp = [] := by simpa using hl
      exact ⟨rfl,rfl,h.head_mod⟩
  have hz := hd.head_size
  rw [hh.1,first_cons,show second [first dp + 1] = 0 from rfl] at hz
  obtain ⟨c,e,hc,he⟩ := single_signs (mark E)
  have hm : absPair (mark E) ∈ (recurse true dp).get c := by
    rw [hh.2.1,mem_singleB]
    exact ⟨by unfold absPair; omega,hc⟩
  obtain ⟨τ,ht,hp⟩ := List.mem_map.mp ((bd_one_B h hl c).mem_iff.mpr hm)
  obtain ⟨ht,hc'⟩ := mem_part.mp ht
  obtain ⟨_,ha,hu,_,_⟩ := b_one_data h hl ht
  have ha' : τ.epsilon = if c = .DD then 0 else 1 := by
    have hb := ha.tailClass_d
    rw [hc'] at hb
    split
    · exact hb.mp (by assumption)
    · have : τ.epsilon ≠ 0 := mt hb.mpr (by assumption)
      omega
  refine ⟨τ,∅,e,⟨ht,by rw [choices_one_B h hl]; simp⟩,fun _ ↦ .inl rfl,?_⟩
  rw [PBP.last_signed ha hu,hp,ha',show lemma_11_1_signed_first_entry
    (absPair (mark E)).1 (absPair (mark E)).2 (if c = .DD then 0 else 1) e = mark E from he,
    ← one_mark (hd.width.trans (by rw [hh.1]; rfl))]

theorem preimage_empty_D (h : OrbitInput [] (bdLabel false)) (hd : IsDiagram [] (bdLabel false) E) :
    HasBDPreimage [] false E := by
  refine ⟨emptyD,∅,0,⟨emptyD_mem,by simp [selections_empty]⟩,by simp,?_⟩
  rw [ACResult.pre_zero,emptyD.cycle_empty _ (emptyD.depth_zero.mpr ⟨rfl,rfl⟩),hd.nil_of_base h rfl]
  rfl

theorem preimage_tail_D (m : ℕ) (hd : IsDiagram (tailRows m) (bdLabel false) E) :
    HasBDPreimage (tailRows m) false E := by
  have hx : bvCols (tailRows m) (bdLabel false) = [2*m+1+1] := rfl
  have hh := hd.head_size
  rw [hx,first_cons,show second [2*m+1+1] = 0 from rfl] at hh
  have hm : mark E ∈ SignTargetSet (2*(m+1)) := by
    change (mark E).1.natAbs + (mark E).2.natAbs = _
    omega
  obtain ⟨⟨t,e⟩,he⟩ := (signedColumnD_bijective m).2 ⟨_,hm⟩
  have ht : BDParam (tailRows m) false t.val ∅ :=
    ⟨column_mem t,by rw [tailRows,choices_last_D (tailRows_input m)]; simp⟩
  refine ⟨t.val,∅,e,ht,fun _ ↦ .inr (by simp [tailRows]),?_⟩
  have hp : lemma_11_1_signed_first_entry t.val.signature.1 t.val.signature.2 t.val.epsilon e =
    mark E := congrArg Subtype.val he
  rw [PBP.last_signed (column_hasTail t) (ht.last_D (tailRows_input m)).1,hp,
    ← one_mark (hd.width.trans (by rw [hx]; rfl))]

theorem preimage_last_D (h : OrbitInput [x,1] (bdLabel false)) (hd : IsDiagram [x,1] (bdLabel false) E) :
    HasBDPreimage [x,1] false E := by
  have hp : x % 2 = 1 := h.head_mod
  have he : [x,1] = tailRows (x/2) := by simp [tailRows]; omega
  rw [he] at hd ⊢
  exact preimage_tail_D _ hd

end DualPart
