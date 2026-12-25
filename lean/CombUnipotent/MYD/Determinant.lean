import CombUnipotent.MYD.CycleWidth

/-!
# The determinant bit, Lemma 11.11 and Proposition 11.12

An orthogonal lift has a nonnegative first positive mark, and the
first pair cannot vanish since the first two BV columns differ.
If the positive marks all vanish, Proposition 11.8 forces all first
negative marks to be strictly negative.
-/

namespace ACResult
open BMSZ.Orbit BMSZ.Orbit.SYD

variable {L R : ACResult} {e f : Fin 2}

theorem truncPlus_ne_iff (L : ACResult) :
    L.truncPlus ≠ [] ↔ ∃ r ∈ L, 0 < (mark r.2).1 := by
  simp only [truncPlus,ne_eq,List.filterMap_eq_nil_iff]
  push Not
  apply exists_congr
  rintro ⟨c,E⟩
  cases E with
  | nil => simp [mark]
  | cons a E => simp [mark]; grind

theorem truncMinus_ne_iff (L : ACResult) :
    L.truncMinus ≠ [] ↔ ∃ r ∈ L, 0 < (mark r.2).2 := by
  simp only [truncMinus,ne_eq,List.filterMap_eq_nil_iff]
  push Not
  apply exists_congr
  rintro ⟨c,E⟩
  cases E with
  | nil => simp [mark]
  | cons a E => simp [mark]; grind

@[simp] theorem pre_zero (L : ACResult) : L.pre 0 = L := by simp [pre,ILS.innerPreTwist]

@[simp] theorem pre_one (L : ACResult) : L.pre 1 = L.twistBD (-1) (-1) := by
  simp [pre,twistBD,ILS.innerPreTwist]

theorem pre_involutive (L : ACResult) (e : Fin 2) : pre (L.pre e) e = L := by
  fin_cases e
  · simp
  · simp [twistBD,List.map_map,Function.comp_def,ILS.twistBD_involutive]

theorem pre_perm (h : L.Perm R) (e : Fin 2) : (L.pre e).Perm (R.pre e) := h.map _

theorem UnitCoeffs.pre (h : L.UnitCoeffs) (e : Fin 2) : UnitCoeffs (L.pre e) := by
  intro r hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  exact h a ha

theorem Width.pre {n : ℕ} (h : L.Width n) (e : Fin 2) : Width (L.pre e) n := by
  fin_cases e
  · exact (pre_zero L).symm ▸ h
  · change Width (L.pre 1) n
    rw [pre_one]; exact h.twist _ _

/-- The first row need not be constant on a balanced cycle. -/
structure HeadSigns (L : ACResult) : Prop where
  nonempty : L ≠ []
  first : ∀ z ∈ L, 0 ≤ (mark z.2).1
  second : L.truncPlus = [] → ∀ z ∈ L, (mark z.2).2 < 0

theorem HeadSigns.no_det (hl : L.HeadSigns) (hr : R.HeadSigns) :
    ¬(L.twistBD (-1) (-1)).Perm R := by
  intro hp
  have hm (r : ℤ × ILS) (h : r ∈ L) : (r.1, ILS.twistBD r.2 (-1) (-1)) ∈ R :=
    hp.mem_iff.mp (List.mem_map.mpr ⟨r,h,rfl⟩)
  have hz : L.truncPlus = [] := by
    by_contra hn
    obtain ⟨r,h,hh⟩ := (truncPlus_ne_iff _).mp hn
    have := hr.first _ (hm r h)
    simp only [mark_det,Prod.fst_neg] at this
    omega
  have hz' : R.truncPlus = [] := by
    by_contra hn
    obtain ⟨z,h,hh⟩ := (truncPlus_ne_iff _).mp hn
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr h)
    have := hl.first r hr
    simp only [mark_det,Prod.fst_neg] at hh
    omega
  obtain ⟨r,h⟩ := List.exists_mem_of_ne_nil _ hl.nonempty
  have h₁ := hl.second hz r h
  have h₂ := hr.second hz' _ (hm r h)
  simp only [mark_det,Prod.snd_neg] at h₂
  omega

theorem HeadSigns.cancel (hl : L.HeadSigns) (hr : R.HeadSigns) (hp : (L.pre e).Perm (R.pre f)) :
    e = f ∧ L.Perm R := by
  by_cases he : e = f
  · subst f
    exact ⟨rfl,by simpa only [pre_involutive] using pre_perm hp e⟩
  fin_cases e <;> fin_cases f <;> simp at he hp
  · exact (hr.no_det hl hp.symm).elim
  · exact (hl.no_det hr hp).elim

end ACResult

namespace PBP
open BMSZ.Orbit BMSZ.Orbit.SYD

theorem first_mark_nonneg {τ : PBP} (ho : IsB τ.γ ∨ τ.γ = .D)
    (wp : PPSet) (z : ℤ × ILS) (hz : z ∈ τ.cycle wp) : 0 ≤ (mark z.2).1 := by
  by_cases hn : τ.depth = 0
  · rw [τ.cycle_empty wp hn] at hz
    rcases ho with (hg|hg)|hg <;> simp [hg,AC.base] at hz <;> subst z <;> decide
  rw [τ.isDescent_descended.cycle_step hn,AC.step] at hz
  have hg : oddFree (ordinary τ.γ) := by rcases ho with (e|e)|e <;> rw [e] <;> rfl
  have hf (L : ACResult) (r : ℤ × ILS)
      (hr : r ∈ L.thetaLift τ.γ τ.signature.1 τ.signature.2) :
      0 ≤ (mark r.2).1 := by
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hr
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hu
    obtain ⟨a,_,_,he⟩ := bd_term (p := τ.signature) hg hY
    simp [he,intPair]
  have hc : ¬(τ.γ = .C ∨ τ.γ = .M) := by unfold IsB at ho; grind
  simp only [ite_eq_right hc] at hz
  split at hz
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    have hh : (mark (ILS.twistBD r.2 1 (-1))).1 = (mark r.2).1 := by
      cases r.2 <;> simp [mark,ILS.twistBD,List.mapIdx_cons,ILS.twistBDRow]
    exact hh.symm ▸ hf _ _ hr
  · exact hf _ _ hz

end PBP

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD
variable {dp dq : DualPart} {τ σ : PBP} {wp wq : PPSet} {e f : Fin 2}

/-- Extended orthogonal input, with the exception (D,0) in Proposition 11.12. -/
structure BDInput (dp : DualPart) (τ : PBP) (wp : PPSet) : Prop where
  valid : OrbitInput dp τ.γ
  mem : (τ,wp) ∈ extended dp τ.γ
  tail : τ.HasTail

theorem BDInput.of_mem (h : OrbitInput dp τ.γ) (ht : (τ,wp) ∈ extended dp τ.γ)
    (ho : PBP.IsB τ.γ ∨ τ.γ = .D) (hne : τ.γ = .D → dp ≠ []) :
    BDInput dp τ wp := by
  refine ⟨h,ht,?_⟩
  cases dp with
  | nil => exact hasTail_of_extended ht (.inl (ho.resolve_right fun hd ↦ hne hd rfl))
  | cons _ _ => exact orthogonal_tail h ht ho

theorem BDInput.orthogonal (h : BDInput dp τ wp) : PBP.IsB τ.γ ∨ τ.γ = .D :=
  h.tail.imp And.left And.left

theorem BDInput.nonempty_D (h : BDInput dp τ wp) (hd : τ.γ = .D) : dp ≠ [] := by
  intro he
  subst dp
  have hh := PBP.empty_cols (empty_depth h.valid h.mem)
  have ht := h.tail
  simp [PBP.HasTail,hd,hh] at ht

theorem BDInput.head_size (h : BDInput dp τ wp) (r : ℤ × ILS) (hr : r ∈ τ.cycle wp) :
    (mark r.2).1.natAbs + (mark r.2).2.natAbs =
      first (bvCols dp τ.γ) - second (bvCols dp τ.γ) := by
  have hs := computeAC_shape h.valid h.mem (τ.computeAC_eq wp) r hr
  have he : first (cols r.2.unmark) = first (bvCols dp τ.γ) := hs 0
  have hf : second (cols r.2.unmark) = second (bvCols dp τ.γ) := hs 1
  have hh := rows_split r.2.unmark
  rw [← abs_mark,absPair] at hh
  rw [← he,← hf,first_cols,second_cols]
  omega

theorem BDInput.plus_zero (h : BDInput dp τ wp) :
    (τ.cycle wp).truncPlus = [] ↔ τ.paperTailSymbol = some .s := by
  obtain ⟨x,hx⟩ := h.tail.symbol
  have hh := ((prop_11_8 h.orthogonal h.valid h.mem).2 x h.tail hx).1
  rw [hx,Option.some.injEq]
  exact not_iff_not.mp hh

theorem BDInput.minus_ne (h : BDInput dp τ wp) :
    (τ.cycle wp).truncMinus ≠ [] ↔ τ.epsilon = 0 := by
  obtain ⟨x,hx⟩ := h.tail.symbol
  rw [PBP.epsilon_zero_iff_paperTailSymbol_d h.tail,hx,Option.some.injEq]
  exact ((prop_11_8 h.orthogonal h.valid h.mem).2 x h.tail hx).2

theorem BDInput.headSigns (h : BDInput dp τ wp) : (τ.cycle wp).HeadSigns := by
  refine ⟨(cycle_nonzero h.valid h.mem).1,PBP.first_mark_nonneg h.orthogonal wp,?_⟩
  intro he r hr
  have h₁ : ¬ 0 < (mark r.2).1 := fun ha ↦ (ACResult.truncPlus_ne_iff _).mpr ⟨_,hr,ha⟩ he
  have hs := h.plus_zero.mp he
  have h₂ : ¬ 0 < (mark r.2).2 := by
    intro ha
    have hd := h.minus_ne.mp ((ACResult.truncMinus_ne_iff _).mpr ⟨_,hr,ha⟩)
    have := (PBP.epsilon_zero_iff_paperTailSymbol_d h.tail).mp hd
    simp [hs] at this
  have hp := PBP.first_mark_nonneg h.orthogonal wp r hr
  have hx := h.head_size r hr
  have hb : second (bvCols dp τ.γ) < first (bvCols dp τ.γ) :=
    bv_first_gt_second h.valid h.tail.orthogonal h.nonempty_D
  omega

/-- No determinant translate can equal another computed cycle, even
at different dimensions. -/
theorem lemma_11_11 (h : BDInput dp τ wp) (h' : BDInput dq σ wq) :
    ¬((τ.cycle wp).twistBD (-1) (-1)).Perm (σ.cycle wq) :=
  h.headSigns.no_det h'.headSigns

theorem BDInput.epsilon_eq (h : BDInput dp τ wp) (h' : BDInput dq σ wq)
    (hp : (τ.cycle wp).Perm (σ.cycle wq)) : τ.epsilon = σ.epsilon := by
  have hm : (τ.cycle wp).truncMinus.Perm (σ.cycle wq).truncMinus := hp.filterMap _
  have he : τ.epsilon = 0 ↔ σ.epsilon = 0 := by
    rw [← h.minus_ne,← h'.minus_ne,← List.length_pos_iff,← List.length_pos_iff,hm.length_eq]
  omega

theorem det_cancel (h : BDInput dp τ wp) (h' : BDInput dq σ wq)
    (hp : ((τ.cycle wp).pre e).Perm ((σ.cycle wq).pre f)) :
    e = f ∧ τ.epsilon = σ.epsilon ∧ (τ.cycle wp).Perm (σ.cycle wq) := by
  obtain ⟨he,hh⟩ := h.headSigns.cancel h'.headSigns hp
  exact ⟨he,h.epsilon_eq h' hh,hh⟩

theorem bvCols_of_ordinary {γ δ : RootType} (hs : ordinary γ = ordinary δ) (dp : DualPart) :
    bvCols dp γ = bvCols dp δ := by
  cases γ <;> cases δ <;> first | rfl | simp [ordinary] at hs

/-- Proposition 11.12 in the free abelian group. -/
theorem prop_11_12 (h : BDInput dp τ wp) (h' : BDInput dp σ wq)
    (hs : ordinary τ.γ = ordinary σ.γ)
    (hp : ACResult.realize ((τ.cycle wp).pre e) = ACResult.realize ((σ.cycle wq).pre f)) :
    e = f ∧ τ.epsilon = σ.epsilon ∧ (τ.cycle wp).realize = (σ.cycle wq).realize := by
  have hw := cycle_width h.valid h.mem
  rw [bvCols_of_ordinary hs] at hw
  have ha : (τ.cycle wp).UnitCoeffs := (τ.cycle_multiplicity wp).1
  have hb : (σ.cycle wq).UnitCoeffs := (σ.cycle_multiplicity wq).1
  have he := (ACResult.realize_eq_iff_perm (ha.pre e) (hb.pre f) (hw.pre e)
    ((cycle_width h'.valid h'.mem).pre f)).mp hp
  obtain ⟨h₁,h₂,h₃⟩ := det_cancel h h' he
  exact ⟨h₁,h₂,ACResult.realize_perm h₃⟩

end DualPart
