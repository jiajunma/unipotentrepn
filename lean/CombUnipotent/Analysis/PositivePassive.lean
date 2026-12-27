import CombUnipotent.Analysis.PositiveMatrixMotion

/-! # The two auxiliary defining spaces. Only the common source acts. -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Heisenberg ClassicalSpace CompactFrame
open scoped InnerProductSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}
  {l : ℕ}
open Polar.Lie RootDensity

variable {s a : Signature}

theorem passive_factor (h : Matched C s) : Nonempty
    (Factor (1 : C.realGroup) s.copies s.zeroWeights (0 : Analysis.Coord s.rank)) := by
  have he : finrank ℂ V = 2*s.copies*s.rank+s.zeroWeights := by
    rw [weights_dim,← C.gradingSignature_sum,h.signature]; rfl
  let A : PositiveDiagonal (1 : C.realGroup) (2*s.copies*s.rank+s.zeroWeights) :=
    ⟨finBasisOfFinrankEq ℂ V he,fun _ ↦ 1,fun _ ↦ one_pos,fun i ↦ by
      rw [Complex.ofReal_one,one_smul]; rfl⟩
  let e : Fin (2*s.copies*s.rank+s.zeroWeights) ≃ Weights.Axes s.rank s.copies s.zeroWeights :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans (Weights.axes_card ..).symm)
  refine ⟨⟨1,1,C.compactGroup.one_mem,(one_mul _).symm,fun _ ↦ rfl,A,e,?_⟩⟩
  intro i
  change 1 = Real.exp (Weights.axis 0 (e i))
  rcases e i with ⟨_,_,b⟩|_ <;> simp [Weights.axis,Weights.pm]

def passive (h : Matched C s) : Defining s (fun _ : Unit ↦ 0) :=
  ⟨V,C,1,fun _ ↦ passive_factor h,rfl⟩

/-- The four defining-space models, with both orthogonal parities and both
symplectic groups distinguished by their labels. -/
theorem passive_exists (s : Signature) :
    ∃ X : Defining.{0} s (fun _ : Unit ↦ 0), Matched X.space s := by
  cases k : s.kind with
  | B => exact ⟨passive (Polar.Lie.orthogonal s (.inl k)),Polar.Lie.orthogonal s (.inl k)⟩
  | D => exact ⟨passive (Polar.Lie.orthogonal s (.inr k)),Polar.Lie.orthogonal s (.inr k)⟩
  | C => exact ⟨passive (Polar.Lie.symplectic s (.inl k)),Polar.Lie.symplectic s (.inl k)⟩
  | M => exact ⟨passive (Polar.Lie.symplectic s (.inr k)),Polar.Lie.symplectic s (.inr k)⟩
  | Cstar => exact ⟨passive (Polar.Lie.quaternionicSymplectic s k),Polar.Lie.quaternionicSymplectic s k⟩
  | Dstar => exact ⟨passive (Polar.Lie.quaternionicOrthogonal s k),Polar.Lie.quaternionicOrthogonal s k⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem matched_dual (hC : Matched C s) (hD : Matched D a)
    (h : s.kind = a.kind.dual ∨ s.kind = (Positive.source a.kind).dual) : D.IsHoweDual C := by
  constructor
  · rw [hC.eps,hD.eps]
    rcases h with h|h <;> cases e : a.kind <;>
      simp [sign,Polar.Lie.diagonal,h,e,Kind.dual,Positive.source]
  · rw [hC.d,hD.d]
    rcases h with h|h <;> cases e : a.kind <;>
      simp [grading,h,e,Kind.dual,Positive.source]

theorem matched_adapted (hC : Matched C s) (hD : Matched D a) (h : C.IsHoweDual D) :
    ∃ l, Nonempty (Adapted (C.howeSpace D h) l) := by
  suffices he : Even (finrank ℂ V * finrank ℂ W) by
    obtain ⟨l,hl⟩ := he
    exact ⟨l,Fixed.howe h (by rw [hl,two_mul])⟩
  have he : sign a = -sign s := hD.eps.symm.trans (h.ε_eq.trans (congrArg Neg.neg hC.eps))
  rw [← C.gradingSignature_sum,← D.gradingSignature_sum,hC.signature,hD.signature]
  change Even (s.dim * a.dim)
  by_cases hs : s.kind = .B
  · have ha : a.kind ≠ .B := by
      intro ha
      norm_num [sign,Polar.Lie.diagonal,hs,ha] at he
    exact (Nat.even_iff.mpr ((ActualMargins.dim_parity a).trans (ite_eq_right ha))).mul_left _
  exact (Nat.even_iff.mpr ((ActualMargins.dim_parity s).trans (ite_eq_right hs))).mul_right _

end BMSZ.Analysis.Symplectic
