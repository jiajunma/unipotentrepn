import CombUnipotent.MYD.BDQuasiImage

/-! # The symplectic and metaplectic quasi-distinguished bijection -/

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD
variable {dp : DualPart} {x : ℕ} {γ : RootType} {τ σ ρ : PBP} {w v : PPSet} {E : ILS}

theorem extended_iff :
    (τ,w) ∈ extended dp γ ↔ τ ∈ atSelection dp γ ∅ ∧ w ∈ selections dp γ := by
  rw [extended,List.mem_product,mem_selectionList]

theorem cm_bd_eq (hm : γ = .C ∨ γ = .M) : γ.dualDescent = bdLabel (decide (γ = .M)) := by
  rcases hm with rfl|rfl <;> rfl

theorem cm_bd_param (h : OrbitInput (x :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (ht : (τ,w) ∈ extended (x :: dp) γ) (u : τ.IsDescent ρ) :
    BDParam dp (decide (γ = .M)) ρ (w.descend γ) := by
  have hl : γ.IsLiftFrom ρ.γ := by
    rw [← ((mem_extended _ _ _ _).mp ht).2.1,u.label]
    exact τ.isLiftFrom_nextType
  have he : ordinary ρ.γ = ordinary (bdLabel (decide (γ = .M))) := by
    rw [← cm_bd_eq hm,ordinary_dual]
    exact (descent_labels (dp := dp) hl).1
  have hu := (descent_input h ht u).2
  exact ⟨mem_bdSpecial.mpr ⟨he,special_of_extended hu⟩,
    by rw [← selections_of_ordinary he]; exact (extended_iff.mp hu).2⟩

theorem cm_zero_selection (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M)
    (hz : orbitDim dp γ = oddDimension γ) : selections dp γ = {∅} := by
  cases dp with
  | nil => exact selections_empty _
  | cons x dp =>
    have hp := h.head_pos
    rcases hm with rfl|rfl <;> simp [orbitDim,oddDimension] at hz
    · cases dp with
      | nil => exact selections_tailed h
      | cons y dp =>
        have hy := h.tail.head_pos
        simp at hz; omega
    · omega

theorem cm_quasi_injective (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M) (hq : Quasi dp γ)
    (ht : (τ,w) ∈ extended dp γ) (hs : (σ,v) ∈ extended dp γ)
    (he : (τ.cycle w).realize = (σ.cycle v).realize) : τ = σ ∧ w = v := by
  by_cases hz : orbitDim dp γ = oddDimension γ
  · have hw := (extended_iff.mp ht).2
    have hv := (extended_iff.mp hs).2
    rw [cm_zero_selection h hm hz,Finset.mem_singleton] at hw hv
    exact ⟨PBP.empty_eq ((depth_iff h ht).mpr hz) ((depth_iff h hs).mpr hz)
      (((mem_extended _ _ _ _).mp ht).2.1.trans ((mem_extended _ _ _ _).mp hs).2.1.symm),
      hw.trans hv.symm⟩
  cases dp with
  | nil => exact (hz ((depth_iff h ht).mp (empty_depth h ht))).elim
  | cons x dp =>
    have u := τ.isDescent_descended
    have z := σ.isDescent_descended
    obtain ⟨hw,hp⟩ := cm_strict_recover h hm ht hs u z (mt (depth_iff h ht).mp hz)
      (mt (depth_iff h hs).mp hz) ((realize_eq_iff_perm h ht h hs rfl).mp he) (hq.strict h hm).ne'
    have hh := h.tail
    have hq' := hq.tail h (.inl rfl)
    rw [cm_bd_eq hm] at hh hq'
    obtain ⟨hd,hv⟩ := lemma_11_13 hh hq' (cm_bd_param h hm ht u) (cm_bd_param h hm hs z) hp
    rw [PPSet.descend_symplectic hm,PPSet.descend_symplectic hm] at hv
    exact ⟨cm_injective hm (extended_iff.mp ht).1 (extended_iff.mp hs).1 u (hd.symm ▸ z),
      PPSet.recover hw hv⟩

theorem cm_preimage_step (h : OrbitInput (x :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (hq : Quasi (x :: dp) γ) (hd : IsDiagram (x :: dp) γ E) :
    ∃ τ w, (τ,w) ∈ extended (x :: dp) γ ∧ τ.cycle w = [(1,E)] := by
  let j := γ.cmExponent (ILS.sign E.tail)
  let G := E.charTwistCM j
  have hG : IsDiagram (x :: dp) γ G := hd.T hm _
  have hF := hG.tail h hq (.inl rfl)
  have hh := h.tail
  have hq' := hq.tail h (.inl rfl)
  rw [cm_bd_eq hm] at hh hq' hF
  obtain ⟨ρ,v,e,hr,hv,he⟩ := lemma_11_14 hh hq' hF
  have hl : γ.IsLiftFrom ρ.γ := by
    have hu := hr.type
    rw [← cm_bd_eq hm] at hu
    rcases hm with rfl|rfl <;> cases ha : ρ.γ <;>
      simp [RootType.IsLiftFrom,RootType.dualDescent,ha,ordinary] at hu ⊢
  obtain ⟨τ,⟨ht,u⟩,_⟩ := (prop_11_16 h hm hr.special hl).mpr fun ha ↦ ((hq.strict h hm).ne' ha).elim
  have hw : v.prepend e ∈ selections (x :: dp) γ := by
    rw [selection_cm h hm (.inl rfl),primitive_zero_cm h hm,cm_bd_eq hm]
    exact ⟨hr.choice,fun ha ↦ ⟨hq.strict h hm,(hv ha).imp_left of_decide_eq_true⟩⟩
  have ha := extended_iff.mpr ⟨ht,hw⟩
  have hg := ((mem_atSelection _ _ _ _).mp ht).1
  refine ⟨τ,v.prepend e,ha,?_⟩
  by_cases hz : τ.depth = 0
  · have hzero : orbitDim (x :: dp) γ = 0 := by
      rw [(depth_iff h ha).mp hz]; rcases hm with rfl|rfl <;> rfl
    rw [τ.cycle_empty _ hz,hg,hd.nil_of_base h hzero]
    rcases hm with rfl|rfl <;> rfl
  have hs : (ρ.cycle v).HasSign (↑ρ.signature.1,↑ρ.signature.2) :=
    fun r hr ↦ (ρ.cycle_valid_sign v r hr).2
  have hs' := hs.pre e
  rw [he] at hs'
  have hu : ILS.sign G.tail = (↑ρ.signature.1,↑ρ.signature.2) := hs' _ List.mem_cons_self
  have hu' : ILS.sign G.tail = ILS.sign E.tail := by
    rw [unmark_sig,unmark_sig,show ∀ F : ILS, ILS.unmark F.tail = F.unmark.tail by intro F; cases F <;> rfl,
      show ILS.unmark E.tail = E.unmark.tail by cases E <;> rfl]
    unfold G
    rw [ILS.unmark_T]
  have hn := hG.nonempty h (mt (depth_iff h ha).mpr hz)
  have hh' := ILS.mark_cons_tail hn
  rw [hG.diagonal hm] at hh'
  have hk := cm_standard (hg.symm ▸ h) (hg.symm ▸ ha) (hg.symm ▸ hm) u hz (hq.strict h hm).ne'
  rw [hk,hg,PPSet.descend_symplectic hm,PPSet.descend_prepend,PPSet.epsilon_prepend,he,← hu,hu']
  change [(1,ILS.charTwistCM ((_,_) :: G.tail) j)] = _
  rw [hh']
  exact congrArg (fun X : ILS ↦ [(1,X)]) (E.charTwistCM_involutive j)

def zeroM := PBP.ofLegal .M (.onShape ⊥ fun _ _ ↦ .dot)
  (.onShape ⊥ fun _ _ ↦ .dot) (by decide +kernel)

theorem zeroM_mem : (zeroM,∅) ∈ extended [] .M := by
  rw [extended_iff,mem_atSelection,selections_empty]
  refine ⟨⟨rfl,?_,?_⟩,by simp⟩ <;> simp only [shapes,regular,List.mergeSort_eq_insertionSort] <;> rfl

abbrev CMExt (dp : DualPart) (γ : RootType) := {a : PBP × PPSet // a ∈ extended dp γ}

noncomputable def cmCycle (dp : DualPart) (γ : RootType) (a : CMExt dp γ) : ILS.MarkedCycle :=
  ACResult.realize (a.val.1.cycle a.val.2)

/-- Proposition 11.17(c), including the zero orbit and the tailed case. -/
theorem prop_11_17_c (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M) (hq : Quasi dp γ) :
    Function.Injective (cmCycle dp γ) ∧ Set.range (cmCycle dp γ) = DiagramSet dp γ := by
  constructor
  · rintro ⟨⟨τ,w⟩,ht⟩ ⟨⟨σ,v⟩,hs⟩ he
    obtain ⟨ha,hb⟩ := cm_quasi_injective h hm hq ht hs he
    exact Subtype.ext (Prod.ext ha hb)
  · ext L
    constructor
    · rintro ⟨⟨⟨τ,w⟩,ht⟩,rfl⟩
      obtain ⟨E,he,hd⟩ := hq.singleton h ht
      exact ⟨E,hd,congrArg ACResult.realize he.symm⟩
    · rintro ⟨E,hd,rfl⟩
      cases dp with
      | nil =>
        rcases hm with rfl|rfl
        · have := h.length_C rfl; simp at this
        · rw [hd.nil_of_base h rfl]
          exact ⟨⟨(zeroM,∅),zeroM_mem⟩,congrArg ACResult.realize (zeroM.cycle_empty ∅
            (zeroM.depth_zero.mpr ⟨rfl,rfl⟩))⟩
      | cons x dp =>
        obtain ⟨τ,w,ht,he⟩ := cm_preimage_step h hm hq hd
        exact ⟨⟨(τ,w),ht⟩,congrArg ACResult.realize he⟩

end DualPart
