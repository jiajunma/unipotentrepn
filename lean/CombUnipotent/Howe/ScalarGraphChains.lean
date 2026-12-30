import CombUnipotent.Howe.ScalarGraphLocal
import CombUnipotent.Howe.ScalarSymChains

/-! # Chain conditions for the compact matrix groups in integral SiegelBasis.degree -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

open Module BMSZ.Analysis.Symplectic.Two
open scoped Matrix
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
set_option maxHeartbeats 3400000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ψ ξ : u.frame.native.large →* ℂ} {L : Sections R}

/-- In the D-star case the grading dimensions are even. The connected
compact picture supplies a single testing line. -/
theorem connected_natural (S : ScalarSection u ψ L) (hs : s = .Dstar)
    (hψ : u.frame.native.Natural ψ) (pos : 0 < R.sig.dim) :
    SiegelResidual.AtMost L.τ 1 := by
  have hk : R.sig.kind = .Cstar := by rw [kind F k,hs]; rfl
  have valid := R.sig.valid
  rw [hk] at valid
  have ev : R.sig.p % 2 = 0 := valid.1
  obtain ⟨n,dim⟩ : ∃ n : ℕ, R.sig.p = 2*n := ⟨R.sig.p / 2,by omega⟩
  have m : 0 < SiegelBasis.degree true n := by
    change 0 < R.sig.p + R.sig.q at pos
    rw [← split F k] at pos
    change 0 < 2*n
    omega
  obtain ⟨E⟩ := graph_basis u (b := true) (n := n) hs dim
  have P : SiegelProper.Domain E S (SiegelCasimir.connected L) n :=
    { sheet := ⟨by simp,fun _ ↦ rfl⟩
      normalized := quaternion_power (.inr hs) hψ pos dim
      support := fun v ↦ ⟨fun _ _ ha ↦ (ha rfl).elim,fun _ ↦ ⟨v,rfl⟩⟩ }
  obtain ⟨T⟩ := graph_local S hψ m E P (fun _ _ ↦ Or.inl rfl)
  simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.card_singleton] using
    T.length S hψ (by simp)

/-- In the odd ordinary case the grading involution has negative determinant. -/
theorem odd_grading (F : Family A U R s xs q) (k : Cases s xs)
    (hd : R.space.d = 1) {n : ℕ} (dim : R.sig.p = 2*n+1) :
    SiegelSteps.determinant R (SiegelComponent.grading R) = -1 := by
  have neg : R.space.gradingSignature.2 = 2*n+1 := by
    rw [R.native.matched.signature]
    exact (split F k).symm.trans dim
  change Fock.full (SiegelSeed.rep R (SiegelComponent.grading R).val) = -1
  rw [SiegelComponent.represented,SiegelComponent.inverter_det R.space hd,neg,pow_succ,pow_mul]
  simp

/-- For odd ordinary rank the two components are interchanged by the central grading. -/
theorem odd_natural (S : ScalarSection u ψ L) (hs : s = .C ∨ s = .M)
    (hψ : u.frame.native.Natural ψ) (pos : 0 < R.sig.dim) {n : ℕ}
    (dim : R.sig.p = 2*n+1) :
    SiegelResidual.AtMost L.τ 2 := by
  obtain ⟨E⟩ := graph_basis u (b := false) (n := n) hs dim
  have hd := (graph_signs F k (b := false) hs).2
  have hc : Continuous (SiegelSteps.determinant R) := by
    simpa only [← SiegelTranslate.component E] using (SiegelProper.continuous E).matrix_det
  let cover := (F.phase k).large
  let j : SiegelComponent.Interchange R :=
    ⟨SiegelComponent.grading R,SiegelComponent.square cover hd,SiegelComponent.central cover hd,
      odd_grading F k hd dim⟩
  let C := SiegelComponent.components S hc j
  have P : SiegelProper.Domain E S C n := by
    refine ⟨⟨fun _ ↦ ⟨rfl,?_⟩,by simp⟩,ordinary_normalized S hs hψ pos dim,?_⟩
    · rw [Fintype.card_fin]
      exact ⟨n,rfl⟩
    intro v
    rw [show v ∈ C.primary ↔ _ from SiegelComponent.support S hc j v]
    constructor
    · intro h a ha
      exact h a ((sq_eq_one_iff.mp (SiegelSteps.determinant_square R a)).resolve_left ha)
    exact fun h a ha ↦ h a (by rw [ha]; norm_num)
  have m : 0 < SiegelBasis.degree false n := Nat.succ_pos _
  obtain ⟨T⟩ := graph_local S hψ m E P (by
    intro G hg
    refine Or.inr ⟨j.k,j.center,?_,(E.model hg).opposite (E.graded hg) cover hd⟩
    exact fun v a ↦ SiegelBarrier.shift S j.k a v)
  intro r h
  have e := (T.length S hψ (SiegelSteps.determinant_square R) r h).trans (Finset.card_insert_le _ _)
  rw [Finset.card_singleton] at e
  exact e

/-- Both characters in D-star or in an ordinary row of odd common grade. -/
theorem graph_chains (S : ScalarSection u ξ L)
    (hs : s = .Dstar ∨ ((s = .C ∨ s = .M) ∧ Odd R.sig.p))
    (hψ : u.frame.native.Natural ψ) (c : ξ = ψ ∨ ξ = reciprocal ψ) :
    ACC L.τ ∧ WellFounded ((· < ·) : Invariant L.τ → _ → Prop) := by
  rcases Nat.eq_zero_or_pos R.sig.dim with h|h
  · exact empty_chains S h
  apply chains_of_natural S hψ c
  intro Y b
  rcases hs with hd|⟨ho,n,dim⟩
  · exact SiegelResidual.chains_of_bound (connected_natural b hd hψ h)
  exact SiegelResidual.chains_of_bound (odd_natural b ho hψ h dim)

/-- The scalar constructor away from positive even ordinary graph rank. -/
theorem chains_except_even (S : ScalarSection u ξ L)
    (hψ : u.frame.native.Natural ψ) (c : ξ = ψ ∨ ξ = reciprocal ψ)
    (size : s = .C ∨ s = .M → R.sig.p ≠ 0 → Odd R.sig.p) :
    ACC L.τ ∧ WellFounded ((· < ·) : Invariant L.τ → _ → Prop) := by
  by_cases zero : R.sig.p = 0
  · apply empty_chains S
    change R.sig.p + R.sig.q = 0
    rw [← split F k,zero]
  by_cases ho : s = .C ∨ s = .M
  · exact graph_chains S (.inr ⟨ho,size ho zero⟩) hψ c
  by_cases hs : s = .Cstar
  · exact skew_chains S hs hψ c
  by_cases hd : s = .Dstar
  · exact graph_chains S (.inl hd) hψ c
  exact symmetric_chains S (by cases s <;> simp_all) hψ c

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
