import CombUnipotent.MYD.CMInverse

/-! # Proposition 11.16 on the original descent function -/

namespace DualPart
open BMSZ.Orbit
variable {dp : DualPart} {γ δ : RootType} {b : ℕ} {τ υ ρ : PBP} {wp : PPSet}

/-- The painting uses the empty selection. Its extension may carry any
primitive selection. -/
def Special (dp : DualPart) (τ : PBP) : Prop := τ ∈ atSelection dp τ.γ ∅

theorem Special.shapes_eq (h : Special dp τ) :
    τ.P.shape = (shapes dp τ.γ ∅).1 ∧ τ.Q.shape = (shapes dp τ.γ ∅).2 :=
  ((mem_atSelection _ _ _ _).mp h).2

theorem Special.extended_empty (h : Special dp τ) : (τ,∅) ∈ extended dp τ.γ :=
  (mem_extended _ _ _ _).mpr ⟨by simp [PPSet.IsPrimitiveFor,PPSet.HasPair],rfl,h.shapes_eq⟩

theorem special_of_extended (ht : (τ,wp) ∈ extended dp γ) : Special dp τ := by
  obtain ⟨_,rfl,hh⟩ := (mem_extended _ _ _ _).mp ht
  exact (mem_atSelection _ _ _ _).mpr ⟨rfl,hh⟩

theorem Special.descend (ht : Special (b :: dp) τ) (h : OrbitInput (b :: dp) τ.γ)
    (hd : τ.IsDescent υ) : Special dp υ :=
  special_of_extended (descent_input h ht.extended_empty hd).2

theorem special_inverse_shapes (h : OrbitInput (b :: dp) γ) (ht : Special dp ρ)
    (hl : γ.IsLiftFrom ρ.γ) :
    ρ.P.shape = (if PBP.descentSide γ = .L then (shapes (b :: dp) γ ∅).1.shiftLeft
      else (shapes (b :: dp) γ ∅).1) ∧
    ρ.Q.shape = (if PBP.descentSide γ = .R then (shapes (b :: dp) γ ∅).2.shiftLeft
      else (shapes (b :: dp) γ ∅).2) := by
  have he := shapes_descend (b :: dp) hl (wp := ∅) (by simp [PPSet.hasPair_one])
  have hw : PPSet.descend ∅ γ = ∅ := by
    cases γ <;> simp [PPSet.descend,PPSet.descendCM,PPSet.descendBD]
  rw [h.regular,List.tail_cons,hw] at he
  rw [ht.shapes_eq.1,ht.shapes_eq.2,he]
  exact ⟨rfl,rfl⟩

theorem M_interlace (dp : DualPart) :
    (shapes dp .M ∅).1.shiftLeft ≤ (shapes dp .M ∅).2 ∧
    (shapes dp .M ∅).2 ≤ (shapes dp .M ∅).1 := by
  have hh (j : ℕ) := shapes_pair dp .M ∅ j
  simp [leftSlot,rightSlot,pairHeights,oddRows,RootType.pairStart] at hh
  constructor
  · rintro ⟨i,j⟩ hi
    rw [YoungDiagram.mem_iff_lt_colLen,YoungDiagram.colLen_shiftLeft,(hh _).1] at hi
    rw [YoungDiagram.mem_iff_lt_colLen,(hh _).2]
    exact hi.trans_le (Nat.div_le_div_right (row_le dp (by omega)))
  · rintro ⟨i,j⟩ hi
    rw [YoungDiagram.mem_iff_lt_colLen,(hh _).2] at hi
    rw [YoungDiagram.mem_iff_lt_colLen,(hh _).1]
    exact hi.trans_le (Nat.div_le_div_right (row_le dp (by omega)))

theorem cm_heights (h : OrbitInput (b :: dp) γ) :
    (γ = .C → (shapes (b :: dp) γ ∅).1.colLen 0 = (first dp + 1)/2 ∧
      (shapes (b :: dp) γ ∅).2.colLen 0 = (b-1)/2) ∧
    (γ = .M → (shapes (b :: dp) γ ∅).1.colLen 0 = b/2 ∧
      (shapes (b :: dp) γ ∅).2.colLen 0 = first dp/2) := by
  have hh := shapes_pair (b :: dp) γ ∅ 0
  have h₁ : row (b :: dp) 1 = b := by rw [row,h.regular]; rfl
  have h₂ : row (b :: dp) 2 = first dp := by rw [row,h.regular]; cases dp <;> rfl
  constructor <;> rintro rfl <;>
    simpa [leftSlot,rightSlot,RootType.pairStart,oddRows,pairHeights,h₁,h₂] using hh

theorem cm_injective (hm : γ = .C ∨ γ = .M) (ht : τ ∈ atSelection dp γ ∅)
    (hu : υ ∈ atSelection dp γ ∅) (h : τ.IsDescent ρ) (k : υ.IsDescent ρ) : τ = υ := by
  obtain ⟨hg,hp,hq⟩ := (mem_atSelection _ _ _ _).mp ht
  obtain ⟨hg',hp',hq'⟩ := (mem_atSelection _ _ _ _).mp hu
  rcases hm with rfl|rfl
  · have hs : (shapes dp .C ∅).2.shiftLeft ≤ (shapes dp .C ∅).1 := by
      rw [← hp,← hq]
      rintro ⟨i,j⟩ hi
      exact YoungDiagram.mem_iff_lt_colLen.mpr
        ((YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_shiftLeft.mp hi)).trans_le
          ((τ.Q_colLen_succ_le_dotScolLen_C hg j).trans
            (PBP.dotScolLen_le_colLen τ.P τ.mono_P j)))
    let t : PBPSet .C (shapes dp .C ∅).1 (shapes dp .C ∅).2 := ⟨τ,hg,hp,hq⟩
    let u : PBPSet .C (shapes dp .C ∅).1 (shapes dp .C ∅).2 := ⟨υ,hg',hp',hq'⟩
    have he := ((PBP.C_descent t hs).unique h).trans (k.unique (PBP.C_descent u hs))
    exact congrArg Subtype.val (descentCD_injective hs (a₁ := t) (a₂ := u) (Subtype.ext he))
  · have he := ((PBP.M_descent hg).unique h).trans (k.unique (PBP.M_descent hg'))
    exact congrArg Subtype.val (descentMB_injective (shapes dp .M ∅).1 (shapes dp .M ∅).2
      ⟨τ,hg,hp,hq⟩ ⟨υ,hg',hp',hq'⟩ he)

theorem C_lift (h : OrbitInput (b :: dp) .C) (ht : Special dp ρ) (hg : ρ.γ = .D)
    (hs : b = first dp → ρ.paperTailSymbol ≠ some .s) :
    ∃ τ ∈ atSelection (b :: dp) .C ∅, τ.IsDescent ρ := by
  have hh := special_inverse_shapes h ht (.inl hg)
  simp [PBP.descentSide] at hh
  obtain ⟨hp,hq⟩ := (cm_heights h).1 rfl
  have ht' : ρ.P.shape.colLen 0 = (first dp + 1)/2 := hh.1 ▸ hp
  have hn := h.head_pos
  have hb := h.head_mod
  simp [oddRows] at hb
  have hm := (sorted_cons.mp h.sorted).1
  have H (i : ℕ) (hi : (i,0) ∈ ρ.P.shape) (he : ρ.P.paint i 0 = .s) :
      i < (shapes (b :: dp) .C ∅).2.colLen 0 := by
    have hi' := YoungDiagram.mem_iff_lt_colLen.mp hi
    by_contra hn'
    have hbe : b = first dp := by omega
    have hd : ρ.HasTail := by
      have h₁ := ht.shapes_eq.2
      rw [hg] at h₁
      right
      refine ⟨hg,?_⟩
      rw [h₁,(special_first_D dp).2]
      have hreg := h.tail.regular
      have hh' : row dp 1 = first dp := by rw [row,hreg]; cases dp <;> rfl
      have hle := row_le dp (show 1 ≤ 2 by decide)
      omega
    exact hs hbe ((PBP.tail_s_D hg hd).mpr (by rwa [show ρ.P.shape.colLen 0 - 1 = i by omega]))
  obtain ⟨τ,hγ,hP,hQ,hd⟩ := PBP.C_preimage hg hh.1 hh.2 H
  exact ⟨τ,(mem_atSelection _ _ _ _).mpr ⟨hγ,hP,hQ⟩,hd⟩

theorem M_lift (h : OrbitInput (b :: dp) .M) (ht : Special dp ρ) (hg : PBP.IsB ρ.γ)
    (hs : b = first dp → ρ.paperTailSymbol ≠ some .s) :
    ∃ τ ∈ atSelection (b :: dp) .M ∅, τ.IsDescent ρ := by
  have hl : RootType.M.IsLiftFrom ρ.γ := by
    right; rcases hg with e|e <;> rw [e] <;> rfl
  have hh := special_inverse_shapes h ht hl
  simp [PBP.descentSide] at hh
  obtain ⟨hp,hq⟩ := (cm_heights h).2 rfl
  have hn := h.head_pos
  have hb := h.head_mod
  simp [oddRows] at hb
  have hm := (sorted_cons.mp h.sorted).1
  obtain ⟨hl₁,hl₂⟩ := M_interlace (b :: dp)
  have H (he : (shapes (b :: dp) .M ∅).1.colLen 0 = (shapes (b :: dp) .M ∅).2.colLen 0)
      (hγ : ρ.γ = .Bminus) :
      1 < (ρ.Q.paint ((shapes (b :: dp) .M ∅).2.colLen 0 - 1) 0).layerOrd := by
    have hbe : b = first dp := by omega
    have hd := hasTail_of_extended ht.extended_empty (.inl hg)
    rw [← hh.2]
    apply lt_of_not_ge
    exact mt (PBP.tail_s_Bminus hγ hd (by rw [hh.2]; omega)).mpr (hs hbe)
  obtain ⟨τ,hγ,hP,hQ,hd⟩ := PBP.M_preimage hg hh.1 hh.2 hl₁ hl₂ (by omega) H
  exact ⟨τ,(mem_atSelection _ _ _ _).mpr ⟨hγ,hP,hQ⟩,hd⟩

/-- For a given painting on the smaller orbit the entire fibre is a
singleton or empty, with the precise criterion of Proposition 11.16. -/
theorem prop_11_16 (h : OrbitInput (b :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (ht : Special dp ρ) (hl : γ.IsLiftFrom ρ.γ) :
    (∃! τ : PBP, τ ∈ atSelection (b :: dp) γ ∅ ∧ τ.IsDescent ρ) ↔
      (b = first dp → ρ.paperTailSymbol ≠ some .s) := by
  constructor
  · rintro ⟨τ,⟨hτ,hk⟩,_⟩ he
    obtain rfl := ((mem_atSelection _ _ _ _).mp hτ).1
    obtain ⟨_,_,hy,hn⟩ := prop_11_16_image h (Special.extended_empty hτ) hm hk he
    rw [hy]
    exact mt Option.some.inj hn
  · intro hs
    suffices ∃ τ ∈ atSelection (b :: dp) γ ∅, τ.IsDescent ρ by
      obtain ⟨τ,hτ,hk⟩ := this
      exact ⟨τ,⟨hτ,hk⟩,fun _ hh ↦ cm_injective hm hh.1 hτ hh.2 hk⟩
    rcases hm with rfl|rfl
    · exact C_lift h ht (by cases e : ρ.γ <;> simp [RootType.IsLiftFrom,e,RootType.dualDescent] at hl ⊢) hs
    · exact M_lift h ht (by cases e : ρ.γ <;>
        simp [RootType.IsLiftFrom,e,RootType.dualDescent,PBP.IsB] at hl ⊢) hs

end DualPart
