import CombUnipotent.MYD.BDQuasiBase

/-! # The image of the orthogonal cycle map for quasi-distinguished dual orbits -/

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD SignatureCounts
variable {dp : DualPart} {x y : ℕ} {b : Bool} {E : ILS} {τ : PBP} {e : Fin 2}

/-- The absolute size of the first group of rows is that of the D tail. -/
theorem bd_mark_size (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hq : Quasi (x :: y :: dp) (bdLabel b)) (hd : IsDiagram (x :: y :: dp) (bdLabel b) E) :
    mark E ∈ SignTargetSet (2*((x-y)/2+1)) := by
  have hf : first (bvCols (x :: y :: dp) (bdLabel b)) = x+1 := by cases b <;> rfl
  have hm := hd.head_size
  rw [hf,bd_second h,ite_eq_right (hq.strict_bd h).ne'] at hm
  have hp := h.tail.head_pos
  have hl := h.head_ge
  have he := (h.head_mod).trans (h.row_mod y (by simp)).symm
  change (mark E).1.natAbs + (mark E).2.natAbs = _
  omega

theorem bd_mark_choice (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hq : Quasi (x :: y :: dp) (bdLabel b)) (hd : IsDiagram (x :: y :: dp) (bdLabel b) E) :
    ∃ (s : ColumnD ((x-y)/2)) (e : Fin 2), mark E = lemma_11_1_signed_first_entry
      s.val.paperTailSignature.1 s.val.paperTailSignature.2 s.val.epsilon e := by
  obtain ⟨⟨s,e⟩,he⟩ := (signedColumnD_bijective ((x-y)/2)).2 ⟨mark E,bd_mark_size h hq hd⟩
  refine ⟨s,e,?_⟩
  rw [← s.val.tailExp_cast,(column_tail_info s).2.2]
  exact congrArg Subtype.val he.symm

/-- Remove two groups of rows, undoing both outer signs and the half-tail twist.
The smaller orbit may have size zero. -/
theorem unstitch (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hq : Quasi (x :: y :: dp) (bdLabel b)) (hd : IsDiagram (x :: y :: dp) (bdLabel b) E)
    (hn : orbitDim (y :: dp) (bdLabel b).dualDescent ≠ oddDimension (bdLabel b).dualDescent)
    (he : mark E = lemma_11_1_signed_first_entry
      τ.paperTailSignature.1 τ.paperTailSignature.2 τ.epsilon e) :
    ∃ F, IsDiagram dp (bdLabel b) F ∧
      τ.stitch (standardParameter (y :: dp) (bdLabel b).dualDescent) F = E.innerPreTwist e := by
  let S := (E.innerPreTwist e).outerPost τ.epsilon
  let G := ILS.charTwistCM S.tail τ.paperGammaTau
  have ho := bd_orthogonal (b := b) rfl
  have hm : (bdLabel b).dualDescent = .C ∨ (bdLabel b).dualDescent = .M := by cases b <;> decide
  have hs : IsDiagram (x :: y :: dp) (bdLabel b) S := (hd.det ho e).post ho τ.epsilon
  have hg : IsDiagram (y :: dp) (bdLabel b).dualDescent G :=
    (hs.tail h hq (.inl rfl)).T hm τ.paperGammaTau
  have ha : mark S = τ.paperTailSignature := ILS.mark_unsigned he
  have hb := ILS.mark_cons_tail (hg.nonempty h.tail hn)
  rw [hg.diagonal hm] at hb
  have hc : S ≠ [] := by
    intro hh
    exact hg.nonempty h.tail hn (by simp [G,hh,ILS.charTwistCM])
  refine ⟨G.tail,hg.tail h.tail (hq.tail h (.inl rfl)) (.inr rfl),?_⟩
  rw [PBP.stitch,hb]
  unfold G
  rw [ILS.charTwistCM_involutive,← ha,ILS.mark_cons_tail hc]
  exact ILS.outerPost_twice _ _

theorem bd_preimage_step (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hq : Quasi (x :: y :: dp) (bdLabel b)) (hd : IsDiagram (x :: y :: dp) (bdLabel b) E)
    (hn : orbitDim (y :: dp) (bdLabel b).dualDescent ≠ oddDimension (bdLabel b).dualDescent)
    (ih : ∀ F, IsDiagram dp (bdLabel b) F → HasBDPreimage dp b F) :
    HasBDPreimage (x :: y :: dp) b E := by
  obtain ⟨s,e,he⟩ := bd_mark_choice h hq hd
  obtain ⟨F,hF,hs⟩ := unstitch h hq hd hn he
  obtain ⟨ρ,v,f,hr,hf,hv⟩ := ih F hF
  obtain ⟨t,ht⟩ := (bdMap_bijective h (hq.strict_bd h)).2 (⟨ρ,hr.paint⟩,s)
  have ha : t.val.descended.descended = ρ := by rw [← bdMap_fst h t,ht]
  have hp := bdMap_tail h t
  rw [ht] at hp
  obtain ⟨hu,hw⟩ := ((bd_tail h t.prop).perm_iff (column_hasTail s)).mp hp
  have hg : t.val.paperGammaTau = s.val.paperGammaTau := by rw [PBP.paperGammaTau,PBP.paperGammaTau,hu]
  have hb : BDParam (x :: y :: dp) b t.val (v.prepend f) :=
    ⟨t.prop,(bd_choice_iff h hq).mpr ⟨hr.choice,hf⟩⟩
  refine ⟨_,_,e,hb,fun _ ↦ .inr (by simp),?_⟩
  rw [hb.standard h hq hn t.val.isDescent_descended t.val.descended.isDescent_descended,
    PPSet.epsilon_prepend,PPSet.descend_prepend,ha,PBP.standard_singleton _ _ hv,
    PBP.stitch,hg,hu,hw,← PBP.stitch,hs]
  change [(1,ILS.innerPreTwist (E.innerPreTwist e) e)] = _
  rw [ILS.innerPreTwist_twice]

/-- Lemma 11.14. The output is a diagram by BDParam.singleton. -/
theorem lemma_11_14 {dp : DualPart} {E : ILS} (h : OrbitInput dp (bdLabel b))
    (hq : Quasi dp (bdLabel b)) (hd : IsDiagram dp (bdLabel b) E) : HasBDPreimage dp b E := by
  match dp with
  | [] =>
    cases b with
    | false => exact preimage_empty_D h hd
    | true => exact preimage_one_B h (by simp) hd
  | [x] =>
    cases b with
    | false => have := h.length_D rfl; simp at this
    | true => exact preimage_one_B h (by simp) hd
  | x :: y :: dp =>
    by_cases hz : orbitDim (y :: dp) (bdLabel b).dualDescent = oddDimension (bdLabel b).dualDescent
    · obtain ⟨rfl,rfl,rfl⟩ := bd_mid_zero h hz
      exact preimage_last_D h hd
    exact bd_preimage_step h hq hd hz (fun _ hF ↦ lemma_11_14 (bd_rest h) (hq.rest h) hF)

abbrev BDExt (dp : DualPart) (b : Bool) := {a : PBP × PPSet // BDParam dp b a.1 a.2}

/-- Equation (11.22) in the free abelian group. -/
noncomputable def bdCycle (dp : DualPart) (b : Bool) (a : BDExt dp b × Fin 2) : ILS.MarkedCycle :=
  ACResult.realize ((a.1.val.1.cycle a.1.val.2).pre a.2)

/-- The canonical inclusion of the set of marked diagrams into the free abelian group. -/
def DiagramSet (dp : DualPart) (γ : RootType) : Set ILS.MarkedCycle :=
  {L | ∃ E, IsDiagram dp γ E ∧ ACResult.realize [(1,E)] = L}

/-- Proposition 11.15. No finiteness or cardinality assumption on marked diagrams. -/
theorem prop_11_15 (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ [])
    (hq : Quasi dp (bdLabel b)) :
    Function.Injective (bdCycle dp b) ∧ Set.range (bdCycle dp b) = DiagramSet dp (bdLabel b) := by
  constructor
  · rintro ⟨⟨⟨τ,w⟩,t⟩,e⟩ ⟨⟨⟨σ,v⟩,s⟩,f⟩ he
    change BDParam dp b τ w at t
    change BDParam dp b σ v at s
    obtain ⟨hef,_,hp⟩ := prop_11_12 (t.input h hn) (s.input h hn) (t.type.trans s.type.symm) he
    have hh := (realize_eq_iff_perm (h.of_ordinary t.type.symm) t.mem
      (h.of_ordinary s.type.symm) s.mem (bvCols_of_ordinary (t.type.trans s.type.symm) _)).mp hp
    obtain ⟨rfl,rfl⟩ := lemma_11_13 h hq t s hh
    exact Prod.ext rfl hef
  · ext L
    constructor
    · rintro ⟨⟨t,e⟩,rfl⟩
      obtain ⟨E,he,hd⟩ := t.prop.det_singleton h hq e
      exact ⟨E,hd,congrArg ACResult.realize he.symm⟩
    · rintro ⟨E,hd,rfl⟩
      obtain ⟨τ,w,e,t,_,he⟩ := lemma_11_14 h hq hd
      exact ⟨(⟨(τ,w),t⟩,e),congrArg ACResult.realize he⟩

end DualPart
