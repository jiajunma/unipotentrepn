import CombUnipotent.MYD.BInverse

/-! # The corrected maps (3.14) and (11.6) on special paintings -/

namespace DualPart
open BMSZ.Orbit
variable {dp : DualPart} {τ σ υ ν ρ : PBP} {γ δ : RootType} {wp : PPSet}

theorem shapes_of_ordinary (hs : ordinary γ = ordinary δ) (dp : DualPart) (wp : PPSet) :
    shapes dp γ wp = shapes dp δ wp := by
  cases γ <;> cases δ <;> first | rfl | simp [ordinary] at hs

theorem Special.same_shapes (ht : Special dp τ) (hs : Special dp σ)
    (he : ordinary τ.γ = ordinary σ.γ) : τ.P.shape = σ.P.shape ∧ τ.Q.shape = σ.Q.shape := by
  rw [ht.shapes_eq.1,ht.shapes_eq.2,hs.shapes_eq.1,hs.shapes_eq.2,shapes_of_ordinary he]
  exact ⟨rfl,rfl⟩

theorem orthogonal_cases (ho : PBP.IsB γ ∨ γ = .D) (he : ordinary γ = ordinary δ) :
    (PBP.IsB γ ∧ PBP.IsB δ) ∨ (γ = .D ∧ δ = .D) := by
  cases γ <;> cases δ <;> simp [ordinary,PBP.IsB] at ho he ⊢

theorem Special.height_B (ht : Special dp τ) (hg : PBP.IsB τ.γ) :
    τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0 := by
  rcases hasTail_of_extended ht.extended_empty (.inl hg) with ⟨_,h⟩|⟨h,_⟩
  · exact h
  · simp [PBP.IsB,h] at hg

/-- Injectivity in both branches of Proposition 11.4. Here equality
of the two tail columns is equality of their multisets in layer order. -/
theorem prop_11_4_injective (ht : Special dp τ) (hs : Special dp σ)
    (ho : PBP.IsB τ.γ ∨ τ.γ = .D) (he : ordinary τ.γ = ordinary σ.γ)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) (h' : σ.IsDescent ν) (k' : ν.IsDescent ρ)
    (hp : τ.paperTailSymbols.Perm σ.paperTailSymbols) : τ = σ := by
  obtain ⟨hP,hQ⟩ := ht.same_shapes hs he
  rcases orthogonal_cases ho he with ⟨hb,hb'⟩|⟨hd,hd'⟩
  · exact PBP.double_injective_B hb hb' hP hQ (ht.height_B hb) h k h' k' hp
  · exact PBP.double_injective_D hd hd' hP hQ h k h' k' hp

theorem same_tail_signature (ht : Special dp τ) (hs : Special dp σ)
    (ho : PBP.IsB τ.γ ∨ τ.γ = .D) (he : ordinary τ.γ = ordinary σ.γ)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) (h' : σ.IsDescent ν) (k' : ν.IsDescent ρ)
    (hsig : τ.signature = σ.signature) : τ.paperTailSignature = σ.paperTailSignature := by
  obtain ⟨hP,hQ⟩ := ht.same_shapes hs he
  rcases orthogonal_cases ho he with ⟨hb,hb'⟩|⟨hd,hd'⟩
  · have ha := PBP.twoStep_signature_B hb h k (ht.height_B hb)
    rw [hsig,hP,PBP.twoStep_signature_B hb' h' k' (hs.height_B hb')] at ha
    exact (add_left_cancel ha).symm
  · have ha := PBP.twoStep_signature_D hd h k
    rw [hsig,hQ,PBP.twoStep_signature_D hd' h' k'] at ha
    exact (add_left_cancel ha).symm

theorem same_tail_multiset (ht : Special dp τ) (hs : Special dp σ)
    (ho : PBP.IsB τ.γ ∨ τ.γ = .D) (he : ordinary τ.γ = ordinary σ.γ)
    (hsig : τ.paperTailSignature = σ.paperTailSignature) (hep : τ.epsilon = σ.epsilon) :
    τ.paperTailSymbols.Perm σ.paperTailSymbols := by
  rcases orthogonal_cases ho he with ⟨hb,hb'⟩|⟨hd,hd'⟩
  · exact PBP.HasTail.perm (.inl ⟨hb,ht.height_B hb⟩) (.inl ⟨hb',hs.height_B hb'⟩) hsig hep
  obtain ⟨hP,hQ⟩ := ht.same_shapes hs he
  by_cases h : τ.Q.shape.colLen 0 < τ.P.shape.colLen 0
  · exact PBP.HasTail.perm (.inr ⟨hd,h⟩) (.inr ⟨hd',by rwa [← hQ,← hP]⟩) hsig hep
  have h₁ := τ.paperTailSymbols_length_D hd
  have h₂ := σ.paperTailSymbols_length_D hd'
  simp only [PBP.tailLen_D,← hP,← hQ,Nat.sub_eq_zero_of_le (le_of_not_gt h),
    List.length_eq_zero_iff] at h₁ h₂
  rw [h₁,h₂]

/-- Stronger than (3.14), as the common first descent is unnecessary. -/
theorem double_injective_signature (ht : Special dp τ) (hs : Special dp σ)
    (ho : PBP.IsB τ.γ ∨ τ.γ = .D) (he : ordinary τ.γ = ordinary σ.γ)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) (h' : σ.IsDescent ν) (k' : ν.IsDescent ρ)
    (hsig : τ.signature = σ.signature) (hep : τ.epsilon = σ.epsilon) : τ = σ :=
  prop_11_4_injective ht hs ho he h k h' k'
    (same_tail_multiset ht hs ho he (same_tail_signature ht hs ho he h k h' k' hsig) hep)

/-- Proposition 3.15(b) for actual descents with either B label or type D. -/
theorem prop_3_15_b (ht : Special dp τ) (hs : Special dp σ)
    (ho : PBP.IsB τ.γ ∨ τ.γ = .D) (he : ordinary τ.γ = ordinary σ.γ)
    (h : τ.IsDescent υ) (k : σ.IsDescent υ)
    (hsig : τ.signature = σ.signature) (hep : τ.epsilon = σ.epsilon) : τ = σ :=
  double_injective_signature ht hs ho he h υ.isDescent_descended k υ.isDescent_descended hsig hep

end DualPart
