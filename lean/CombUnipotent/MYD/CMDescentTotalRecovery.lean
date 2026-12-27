import CombUnipotent.MYD.CMDescentTotalSigns

/-! # Proposition 11.17 and the two possible descent-signature sets -/

noncomputable section
namespace BMSZ.Orbit.MYD
open SYD _root_.ILS _root_.ACResult DualPart
open scoped Classical
variable {dp : DualPart} {γ : RootType} {b : ℕ} {τ ρ υ σ : PBP} {w v : PPSet}

/-- (11.33) with the single signature of (11.26) on the strict branch. -/
def cmSignatureSet (dp : DualPart) (ρ : PBP) : Finset (ℤ × ℤ) :=
  let p := (ρ.signature.1 : ℤ)
  let q := (ρ.signature.2 : ℤ)
  if first dp = second dp then
    if ρ.paperTailSymbol = some .d then {(p-1,q),(p,q-1)} else {(p-1,q)}
  else {(p,q)}

theorem cm_integral_base (hm : γ = .C ∨ γ = .M)
    (ht : (τ,w) ∈ extended dp γ) (hn : τ.depth = 0) :
    descentSigns (τ.cycle w).realize = {(0,0)} := by
  rw [τ.cycle_empty w hn,((mem_extended _ _ _ _).mp ht).2.1]
  have he : (AC.base γ).realize = generator [] := by
    rcases hm with rfl|rfl <;> simp [AC.base,realize,generator]
  rw [he,descentSigns_generator]
  rfl

theorem cm_strict_signs (h : OrbitInput (b :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (ht : (τ,w) ∈ extended (b :: dp) γ) (k : τ.IsDescent ρ) (he : b ≠ first dp) :
    descentSigns (τ.cycle w).realize = {intPair ρ.signature} := by
  by_cases hn : τ.depth = 0
  · have hg : γ = .C := by
      refine hm.resolve_right fun hg ↦ ?_
      have hh := (depth_iff h ht).mp hn
      have hb := h.head_pos
      simp [orbitDim,oddDimension,hg] at hh
      omega
    rw [cm_integral_base hm ht hn,(cm_empty_data h hm ht k hn).1,ite_eq_left hg]
    rfl
  obtain rfl := ((mem_extended _ _ _ _).mp ht).2.1
  apply descentSigns_singleton (integral_cycle h ht).1
  intro z hz
  obtain ⟨r,hr,rfl⟩ := (mem_realize (τ.cycle_multiplicity _).1 z).mp hz
  rw [descentSignAt_eq]
  exact descent_sign_strict h ht hm k hn he r hr

/-- The zero-depth M descent is B+ of signature (1,0) and tail c.
Thus it satisfies the same singleton formula as the non-d tie. -/
theorem cm_signature_set (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M)
    (ht : (τ,w) ∈ extended dp γ) (k : τ.IsDescent ρ) :
    descentSigns (τ.cycle w).realize = cmSignatureSet dp ρ := by
  cases dp with
  | nil =>
    have hn := empty_depth h ht
    have hg := hm.resolve_left (by rintro rfl; have := h.length_C rfl; simp at this)
    have ha := empty_M_label hn (((mem_extended _ _ _ _).mp ht).2.1.trans hg) k
    have hx := PBP.empty_tail_B (k.empty hn) (.inl ha)
    rw [cm_integral_base hm ht hn]
    simp [cmSignatureSet,hx,ha,first,second,(cm_empty_data h hm ht k hn).1,hg]
  | cons b dp =>
    simp only [cmSignatureSet,first_cons,← first_tail (b :: dp),List.tail_cons]
    split
    · next he => exact eq_11_33 h hm ht k he
    · next he => exact cm_strict_signs h hm ht k he

theorem cm_signature_bounds (he : first dp = second dp) (ρ : PBP) :
    let p := (ρ.signature.1 : ℤ)
    let q := (ρ.signature.2 : ℤ)
    (p-1,q) ∈ cmSignatureSet dp ρ ∧
    (∀ z ∈ cmSignatureSet dp ρ, z = (p-1,q) ∨ z = (p,q-1)) ∧
    ((p,q-1) ∈ cmSignatureSet dp ρ ↔ ρ.paperTailSymbol = some .d) := by
  intro p q
  have hn : (p,q-1) ≠ (p-1,q) := by simp only [ne_eq,Prod.mk.injEq]; omega
  have hh : cmSignatureSet dp ρ =
      if ρ.paperTailSymbol = some .d then {(p-1,q),(p,q-1)} else {(p-1,q)} := by
    simp only [cmSignatureSet,he,ite_true,p,q]
  rw [hh]
  split <;> simp_all

/-- The smaller signature is already determined by the signature set.
In the tied case the set also detects the d tail. -/
theorem cm_support_recover (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M)
    (ht : (τ,w) ∈ extended dp γ) (hu : (υ,v) ∈ extended dp γ)
    (k : τ.IsDescent ρ) (l : υ.IsDescent σ)
    (hh : descentSigns (τ.cycle w).realize = descentSigns (υ.cycle v).realize) :
    ρ.signature = σ.signature ∧ (first dp = second dp →
      (ρ.paperTailSymbol = some .d ↔ σ.paperTailSymbol = some .d)) := by
  rw [cm_signature_set h hm ht k,cm_signature_set h hm hu l] at hh
  by_cases he : first dp = second dp
  · obtain ⟨ha,hb,hc⟩ := cm_signature_bounds he ρ
    obtain ⟨ha',hb',hc'⟩ := cm_signature_bounds he σ
    rw [hh] at ha
    rw [← hh] at ha'
    have h₁ := hb _ ha'
    have h₂ := hb' _ ha
    simp only [Prod.mk.injEq] at h₁ h₂
    have hs : ρ.signature = σ.signature := by ext <;> omega
    refine ⟨hs,fun _ ↦ ?_⟩
    rw [← hc,← hc',hh,hs]
  · exact ⟨by simpa [cmSignatureSet,he,Prod.ext_iff] using hh,fun h ↦ (he h).elim⟩

/-- Proposition 11.17(a), including injectivity after forgetting marks. -/
theorem prop_11_17_a_integral (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ) :
    (τ.cycle w).realize ≠ 0 ∧ MultiplicityFree (τ.cycle w).realize :=
  ⟨(integral_cycle h ht).1,MultiplicityFree.realize (τ.cycle_multiplicity _)⟩

/-- Recovery in Proposition 11.17(b) at the integral level. The strict
branch recovers the smaller cycle itself, even at depth zero. -/
theorem cm_integral_recovery (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M)
    (ht : (τ,w) ∈ extended dp γ) (hu : (υ,v) ∈ extended dp γ)
    (k : τ.IsDescent ρ) (l : υ.IsDescent σ)
    (hh : (τ.cycle w).realize = (υ.cycle v).realize) :
    ρ.signature = σ.signature ∧ w.epsilon = v.epsilon ∧
    (first dp = second dp → w.epsilon = 0 ∧
      (ρ.paperTailSymbol = some .d ↔ σ.paperTailSymbol = some .d)) ∧
    (first dp ≠ second dp →
      (ρ.cycle (w.descend γ)).realize = (σ.cycle (v.descend γ)).realize) := by
  obtain ⟨hs,hd⟩ := cm_support_recover h hm ht hu k l (congrArg descentSigns hh)
  refine ⟨hs,(prop_11_17_b h hm ht hu k l hh).2,fun he ↦ ⟨?_,hd he⟩,?_⟩
  · cases dp with
    | nil => exact (cm_empty_data h hm ht k (empty_depth h ht)).2
    | cons b dp =>
      obtain rfl := ((mem_extended _ _ _ _).mp ht).2.1
      rw [first_cons,← first_tail,List.tail_cons] at he
      exact cm_tie_primitive h ht hm he
  · intro hn
    have he := (depth_iff h ht).trans (depth_iff h hu).symm
    by_cases hz : τ.depth = 0
    · have hsel := cm_zero_selection h hm ((depth_iff h ht).mp hz)
      have hw := (extended_iff.mp ht).2
      have hv := (extended_iff.mp hu).2
      rw [hsel,Finset.mem_singleton] at hw hv
      obtain rfl := PBP.empty_eq hz (he.mp hz)
        (((mem_extended _ _ _ _).mp ht).2.1.trans ((mem_extended _ _ _ _).mp hu).2.1.symm)
      rw [k.unique l,hw,hv]
    cases dp with
    | nil => exact (hn rfl).elim
    | cons b dp =>
      rw [first_cons,← first_tail,List.tail_cons] at hn
      exact realize_perm (cm_strict_recover h hm ht hu k l hz (mt he.mpr hz)
        ((realize_eq_iff_perm h ht h hu rfl).mp hh) hn).2

end BMSZ.Orbit.MYD
