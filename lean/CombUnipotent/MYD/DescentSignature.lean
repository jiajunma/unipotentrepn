import CombUnipotent.MYD.Determinant

/-! # Descent signatures in Section 11.5 -/

namespace ACResult
open BMSZ.Orbit.SYD

/-- Signature of the naive descent of the underlying signed diagram. -/
def descentSign (z : ℤ × ILS) := ILS.sign z.2.tail

/-- All terms have the same signature. -/
def HasSign (L : ACResult) (s : ℤ × ℤ) := ∀ r ∈ L, ILS.sign r.2 = s

variable {L R : ACResult} {s t : ℤ × ℤ} {j k : ℤ}

theorem HasSign.pre (h : L.HasSign s) (e : Fin 2) : HasSign (L.pre e) s := by
  intro r hr
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  exact (ILS.innerPreTwist_sign z.2 e).trans (h z hz)

theorem HasSign.plus (h : L.HasSign s) : L.truncPlus.HasSign (s.1-1,s.2) := by
  intro r hr
  obtain ⟨⟨c,E⟩,hm,he⟩ := List.mem_filterMap.mp hr
  have hs : ILS.sign E = s := h _ hm
  cases E with
  | nil => contradiction
  | cons a E =>
    simp only at he
    split at he
    · rename_i ha
      obtain rfl := Option.some.inj he
      rw [← hs]
      exact ILS.sign_dec_fst _ _ _ ha
    · contradiction

theorem HasSign.minus (h : L.HasSign s) : L.truncMinus.HasSign (s.1,s.2-1) := by
  intro r hr
  obtain ⟨⟨c,E⟩,hm,he⟩ := List.mem_filterMap.mp hr
  have hs : ILS.sign E = s := h _ hm
  cases E with
  | nil => contradiction
  | cons a E =>
    simp only at he
    split at he
    · rename_i ha
      obtain rfl := Option.some.inj he
      rw [← hs]
      exact ILS.sign_dec_snd _ _ _ ha
    · contradiction

theorem HasSign.cmAugment (h : L.HasSign s) (z : ℤ × ILS) (hz : z ∈ L.cmAugment j k) :
    descentSign z = s := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  have hu : ILS.unmark (ILS.charTwistCM (ILS.augment (k,k) r.2) j).tail = ILS.unmark r.2 := by
    rw [show ∀ X : ILS, ILS.unmark X.tail = X.unmark.tail by intro X; cases X <;> rfl,
      ILS.unmark_T]
    rfl
  unfold descentSign
  dsimp only
  rw [unmark_sig,hu,← unmark_sig]
  exact h r hr

/-- The output signatures in (11.33), including the compulsory plus case. -/
def SplitSigns (L : ACResult) (s : ℤ × ℤ) : Prop :=
  (∃ z ∈ L, descentSign z = (s.1-1,s.2)) ∧
  ∀ z ∈ L, descentSign z = (s.1-1,s.2) ∨ descentSign z = (s.1,s.2-1)

theorem splitSigns (h : L.HasSign s) (hp : L.truncPlus ≠ [])
    (he : R.Perm (L.truncPlus.cmAugment j 0 ++ L.truncMinus.cmAugment j 0)) :
    R.SplitSigns s := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ((cmAugment_ne _ j 0).mpr hp)
  refine ⟨⟨z,he.mem_iff.mpr (List.mem_append_left _ hz),h.plus.cmAugment z hz⟩,?_⟩
  intro z hz
  exact (List.mem_append.mp (he.mem_iff.mp hz)).imp (h.plus.cmAugment z) (h.minus.cmAugment z)

theorem SplitSigns.recover (h : L.SplitSigns s) (h' : R.SplitSigns t) (hp : L.Perm R) :
    s = t := by
  obtain ⟨x,hx,ex⟩ := h.1
  obtain ⟨y,hy,ey⟩ := h'.1
  have h₁ := h'.2 x (hp.mem_iff.mp hx)
  have h₂ := h.2 y (hp.mem_iff.mpr hy)
  rw [ex] at h₁
  rw [ey] at h₂
  simp only [Prod.mk.injEq] at h₁ h₂
  ext <;> omega

end ACResult

namespace DualPart
open BMSZ.Orbit
variable {dp : DualPart} {γ : RootType} {b : ℕ} {υ ρ ν σ : PBP} {wp wq : PPSet}

theorem descent_sign_strict (h : OrbitInput (b :: dp) υ.γ)
    (ht : (υ,wp) ∈ extended (b :: dp) υ.γ) (hm : υ.γ = .C ∨ υ.γ = .M)
    (k : υ.IsDescent ρ) (hn : υ.depth ≠ 0) (he : b ≠ first dp) :
    ∀ z ∈ υ.cycle wp, ACResult.descentSign z = (↑ρ.signature.1,↑ρ.signature.2) := by
  rw [cm_standard h ht hm k hn he]
  have hs : (ρ.cycle (wp.descend υ.γ)).HasSign (↑ρ.signature.1,↑ρ.signature.2) :=
    fun r hr ↦ (ρ.cycle_valid_sign _ r hr).2
  exact (hs.pre _).cmAugment

theorem descent_sign_split (h : OrbitInput (b :: dp) υ.γ)
    (ht : (υ,wp) ∈ extended (b :: dp) υ.γ) (hm : υ.γ = .C ∨ υ.γ = .M)
    (k : υ.IsDescent ρ) (hn : υ.depth ≠ 0) (he : b = first dp) :
    (υ.cycle wp).SplitSigns (↑ρ.signature.1,↑ρ.signature.2) :=
  ACResult.splitSigns (fun r hr ↦ (ρ.cycle_valid_sign _ r hr).2) (cm_tie_plus h ht hm k he)
    (cm_split h ht hm k hn he)

theorem descent_sign_recover (h : OrbitInput (b :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (ht : (υ,wp) ∈ extended (b :: dp) γ) (ht' : (ν,wq) ∈ extended (b :: dp) γ)
    (k : υ.IsDescent ρ) (k' : ν.IsDescent σ)
    (hn : υ.depth ≠ 0) (hn' : ν.depth ≠ 0) (hp : (υ.cycle wp).Perm (ν.cycle wq)) :
    ρ.signature = σ.signature := by
  have hg := ((mem_extended _ _ _ _).mp ht).2.1
  have hg' := ((mem_extended _ _ _ _).mp ht').2.1
  have he : ((ρ.signature.1 : ℤ),(ρ.signature.2 : ℤ)) = (↑σ.signature.1,↑σ.signature.2) := by
    by_cases hb : b = first dp
    · exact (descent_sign_split (hg.symm ▸ h) (hg.symm ▸ ht) (hg.symm ▸ hm) k hn hb).recover
        (descent_sign_split (hg'.symm ▸ h) (hg'.symm ▸ ht') (hg'.symm ▸ hm) k' hn' hb) hp
    · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (cycle_nonzero h ht).1
      exact (descent_sign_strict (hg.symm ▸ h) (hg.symm ▸ ht) (hg.symm ▸ hm) k hn hb z hz).symm.trans
        (descent_sign_strict (hg'.symm ▸ h) (hg'.symm ▸ ht') (hg'.symm ▸ hm) k' hn' hb z
          (hp.mem_iff.mp hz))
  simpa [Prod.ext_iff] using he

end DualPart

namespace DualPart
open BMSZ.Orbit
variable {dp : DualPart} {γ : RootType} {b : ℕ} {υ ρ ν σ : PBP} {wp wq : PPSet}

theorem cm_strict_pre (h : OrbitInput (b :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (ht : (υ,wp) ∈ extended (b :: dp) γ) (ht' : (ν,wq) ∈ extended (b :: dp) γ)
    (k : υ.IsDescent ρ) (k' : ν.IsDescent σ)
    (hn : υ.depth ≠ 0) (hn' : ν.depth ≠ 0) (hp : (υ.cycle wp).Perm (ν.cycle wq))
    (hb : b ≠ first dp) :
    ((ρ.cycle (wp.descend γ)).pre wp.epsilon).Perm ((σ.cycle (wq.descend γ)).pre wq.epsilon) := by
  have hs := descent_sign_recover h hm ht ht' k k' hn hn' hp
  have hg := ((mem_extended _ _ _ _).mp ht).2.1
  have hg' := ((mem_extended _ _ _ _).mp ht').2.1
  have a := cm_standard (hg.symm ▸ h) (hg.symm ▸ ht) (hg.symm ▸ hm) k hn hb
  have a' := cm_standard (hg'.symm ▸ h) (hg'.symm ▸ ht') (hg'.symm ▸ hm) k' hn' hb
  rw [a,a',hg,hg',hs] at hp
  exact ACResult.cmAugment_inj _ _ hp

theorem cm_tailed_bit (h : OrbitInput [b] .C) (ht : (υ,wp) ∈ extended [b] .C) :
    wp.epsilon = 0 := by
  have hn : 0 ∉ wp := by
    intro hw
    have hh := ((mem_extended _ _ _ _).mp ht).1 1 ((wp.hasPair_one _).mpr ⟨.inl rfl,hw⟩)
    have ho := h.head_mod
    simp [row,h.regular,oddRows] at hh ho
    omega
  simp [PPSet.epsilon,hn]

theorem cm_strict_recover (h : OrbitInput (b :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (ht : (υ,wp) ∈ extended (b :: dp) γ) (ht' : (ν,wq) ∈ extended (b :: dp) γ)
    (k : υ.IsDescent ρ) (k' : ν.IsDescent σ)
    (hn : υ.depth ≠ 0) (hn' : ν.depth ≠ 0) (hp : (υ.cycle wp).Perm (ν.cycle wq))
    (hb : b ≠ first dp) :
    wp.epsilon = wq.epsilon ∧
      (ρ.cycle (wp.descend γ)).Perm (σ.cycle (wq.descend γ)) := by
  have he := cm_strict_pre h hm ht ht' k k' hn hn' hp hb
  by_cases hc : γ = .C ∧ dp = []
  · obtain ⟨rfl,rfl⟩ := hc
    rw [cm_tailed_bit h ht,cm_tailed_bit h ht',ACResult.pre_zero,ACResult.pre_zero] at he
    exact ⟨(cm_tailed_bit h ht).trans (cm_tailed_bit h ht').symm,he⟩
  have bd {ζ η : PBP} {p : PPSet} (ht : (ζ,p) ∈ extended (b :: dp) γ)
      (hk : ζ.IsDescent η) : BDInput dp η (p.descend γ) := by
    obtain ⟨hi,hu⟩ := descent_input h ht hk
    have hg := ((mem_extended _ _ _ _).mp ht).2.1
    refine BDInput.of_mem hi hu (cm_source_orthogonal (hg.symm ▸ hm) hk) ?_
    intro hd hnil
    apply hc
    refine ⟨hm.resolve_right ?_,hnil⟩
    intro hM
    rw [hk.label,PBP.nextType,dite_eq_left (hg.trans hM),PBP.descentType_M] at hd
    split at hd <;> contradiction
  obtain ⟨h₁,_,h₂⟩ := det_cancel (bd ht k) (bd ht' k') he
  exact ⟨h₁,h₂⟩

theorem cm_empty_data (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M)
    (ht : (υ,wp) ∈ extended dp γ) (k : υ.IsDescent ρ) (hn : υ.depth = 0) :
    ρ.signature = (if γ = .C then (0,0) else (1,0)) ∧ wp.epsilon = 0 := by
  have hg := ((mem_extended _ _ _ _).mp ht).2.1
  have hs := PBP.empty_signature (k.empty hn)
  have hd := (depth_iff h ht).mp hn
  constructor
  · rcases hm with rfl|rfl
    · have hh : ρ.γ = .D := by simp [k.label,PBP.nextType,hg,PBP.descentType]
      simp [hh,PBP.tag,Prod.ext_iff] at hs ⊢
      exact hs
    · have hh : ρ.γ = .Bplus := by
        rw [k.label,PBP.nextType,dite_eq_left hg,PBP.descentType_M,ite_eq_right]
        rintro ⟨z,hz⟩
        have hcell := (YoungDiagram.mem_cells _).mp (Finset.mem_filter.mp hz).1
        rw [(υ.depth_zero.mp hn).1] at hcell
        exact YoungDiagram.notMem_bot _ hcell
      simp [hh,PBP.tag,Prod.ext_iff] at hs ⊢
      exact hs
  · have hw : 0 ∉ wp := by
      intro hw
      have hh := ((mem_extended _ _ _ _).mp ht).1 1 ((wp.hasPair_one _).mpr ⟨hm,hw⟩)
      have hu : row dp 1 ≤ dp.sum := by
        rw [row,h.regular]
        cases dp with
        | nil => exact le_rfl
        | cons b dp => exact Nat.le_add_right _ _
      rcases hm with rfl|rfl <;> simp [orbitDim,oddDimension] at hd <;> omega
    simp [PPSet.epsilon,hw]

/-- Proposition 11.17(b) with equality in the free abelian group.
The two orthogonal extensions may differ. -/
theorem prop_11_17_b (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M)
    (ht : (υ,wp) ∈ extended dp γ) (ht' : (ν,wq) ∈ extended dp γ)
    (k : υ.IsDescent ρ) (k' : ν.IsDescent σ)
    (he : (υ.cycle wp).realize = (ν.cycle wq).realize) :
    ρ.signature = σ.signature ∧ wp.epsilon = wq.epsilon := by
  have hp := (realize_eq_iff_perm h ht h ht' rfl).mp he
  have hd := (depth_iff h ht).trans (depth_iff h ht').symm
  by_cases hn : υ.depth = 0
  · obtain ⟨hs,hw⟩ := cm_empty_data h hm ht k hn
    obtain ⟨hs',hw'⟩ := cm_empty_data h hm ht' k' (hd.mp hn)
    exact ⟨hs.trans hs'.symm,hw.trans hw'.symm⟩
  have hn' := mt hd.mpr hn
  cases dp with
  | nil => exact (hn (empty_depth h ht)).elim
  | cons b dp =>
    refine ⟨descent_sign_recover h hm ht ht' k k' hn hn' hp,?_⟩
    by_cases hb : b = first dp
    · have hg := ((mem_extended _ _ _ _).mp ht).2.1
      have hg' := ((mem_extended _ _ _ _).mp ht').2.1
      exact (cm_tie_primitive (hg.symm ▸ h) (hg.symm ▸ ht) (hg.symm ▸ hm) hb).trans
        (cm_tie_primitive (hg'.symm ▸ h) (hg'.symm ▸ ht') (hg'.symm ▸ hm) hb).symm
    · exact (cm_strict_recover h hm ht ht' k k' hn hn' hp hb).1

end DualPart
