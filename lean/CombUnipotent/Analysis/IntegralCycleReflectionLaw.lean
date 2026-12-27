import CombUnipotent.Analysis.IntegralCycleReflectionLift

/-! # Checking the powers on the complex groups against all six real forms -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open InductionStep Symplectic PolynomialImage
open scoped Classical

open Graded BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal BMSZ.Orbit.MYD
variable {S A : Stage} {γ : RootType} (hd : A.sig.kind = S.sig.kind.dual)

theorem balance (S : Stage) :
    Two.imbalance S.sig = ((S.space.gradingSignature.1:ℤ)-S.space.gradingSignature.2) := by
  rw [S.native.matched.signature]
  rfl

theorem odd_difference (S : Stage) (h : S.sig.kind = .B) :
    ((S.space.gradingSignature.1:ℤ)-S.space.gradingSignature.2) % 2 = 1 := by
  have hs := stage_valid S
  rw [h] at hs
  change (_ + _) % 2 = 1 at hs
  omega

theorem det {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (k : Kind) (e : ℤ) (x : group C k) :
    gradeDet C ((cover C k e).rep x) 1 = delta C (projection C k x) := rfl

include hd

theorem ordinary_law (hk : S.sig.kind = ordinary γ) :
    Vacuum (sourceCover S A) (targetCover S A) γ A.space.gradingSignature
      S.space.gradingSignature (root A.space A.sig.kind) (root S.space S.sig.kind) := by
  constructor
  · rw [sourceCover,balance,hd,hk]
    cases γ <;> intro x
    · exact ⟨rfl,square _ .M rfl x⟩
    · exact ⟨rfl,square _ .M rfl x⟩
    · exact ⟨zpow_zero (line _ .D x),DFunLike.congr_fun (trivial _ .D (by decide)) x⟩
    · exact ⟨rfl,DFunLike.congr_fun (trivial _ .C (by decide)) x⟩
    exact ⟨zpow_zero (line _ .B x),DFunLike.congr_fun (trivial _ .B (by decide)) x⟩
  · rw [targetCover,balance,hk]
    cases γ <;> intro x
    · exact ⟨zpow_zero (line _ .B x),DFunLike.congr_fun (trivial _ .B (by decide)) x⟩
    · exact ⟨zpow_zero (line _ .B x),DFunLike.congr_fun (trivial _ .B (by decide)) x⟩
    · exact ⟨rfl,DFunLike.congr_fun (trivial _ .C (by decide)) x⟩
    · exact ⟨zpow_zero (line _ .D x),DFunLike.congr_fun (trivial _ .D (by decide)) x⟩
    exact ⟨rfl,square _ .M rfl x⟩
  · intro hm
    exact odd_difference A (by rw [hd,hk,hm];rfl)
  rintro (rfl|rfl) <;> exact odd_difference S hk

theorem star_law (hq : quaternionic S.sig.kind) :
    StarVacuum (sourceCover S A) (targetCover S A) := by
  have h := (stage_kind A).1
  rw [hd] at h
  unfold StarVacuum sourceCover targetCover
  rw [balance,balance,hd]
  cases he : S.sig.kind <;>
    simp [he,quaternionic,Kind.dual,ordinaryGrade,oddFree] at hq h
  · constructor
    · exact fun _ ↦ ⟨fun _ ↦ rfl,fun x ↦ zpow_zero (line _ .Cstar x)⟩
    intro he
    norm_num [h] at he
  constructor
  · intro he
    norm_num [h] at he
  exact fun _ ↦ ⟨fun x ↦ zpow_zero (line _ .Cstar x),fun _ ↦ rfl⟩

omit hd in
theorem genuine {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {k : Kind} {e : ℤ} (hm : k = .M)
    (he : e % 2 = 1) (x : group C k) (h : projection C k x = 1) (hn : x ≠ 1) :
    (cover C k e).vacuum x = -1 := by
  subst k
  rw [((kernel C x).mp h).resolve_left hn,deck_power,Two.Fock.odd_minus_one e he]

theorem signed_source (hm : A.sig.kind = .M)
    (x : G A) (h : projection A.space A.sig.kind x = 1) (hn : x ≠ 1) :
    (sourceCover S A).vacuum x = -1 := by
  have hb : S.sig.kind = .B := by
    cases he : S.sig.kind <;> simp [he,hm,Kind.dual] at hd ⊢
  apply genuine hm _ x h hn
  rw [hm,balance]
  exact odd_difference S hb

theorem signed_target (hm : S.sig.kind = .M)
    (x : G S) (h : projection S.space S.sig.kind x = 1) (hn : x ≠ 1) :
    (targetCover S A).vacuum x = -1 := by
  have hb : A.sig.kind = .B := by rw [hd,hm]; rfl
  apply genuine hm _ x h hn
  rw [hm,balance,Two.exponent]
  have := odd_difference A hb
  omega

theorem even_source (h : A.sig.kind = .C ∨ A.sig.kind = .Dstar) :
    Two.imbalance S.sig = 2 * Two.exponent A.sig.kind (Two.imbalance S.sig) := by
  have ha : Two.unitaryGrade A.sig.kind := h.imp_right Or.inr
  exact (Two.Fock.power_matching (S := A.sig) (T := S.sig)
    (Two.Fock.Matching.symm (.inl hd)) ha).2 (by rcases h with h|h <;> simp [h])

theorem even_target (h : S.sig.kind = .C ∨ S.sig.kind = .Dstar) :
    Two.imbalance A.sig = 2 * Two.exponent S.sig.kind (Two.imbalance A.sig) := by
  have hs : Two.unitaryGrade S.sig.kind := h.imp_right Or.inr
  exact (Two.Fock.power_matching (S := S.sig) (T := A.sig)
    (.inl hd) hs).2 (by rcases h with h|h <;> simp [h])

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot
