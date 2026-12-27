import CombUnipotent.Analysis.IntegralCycleFamilyCover

/-! # The common marked theory and the vacuum on each leg -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot
variable {S A : ClassicalGroup} {γ : RootType} (hd : A.sig.kind = S.sig.kind.dual)

theorem signedDifference (S : ClassicalGroup) :
    Two.imbalance S.sig = ((S.space.gradingSignature.1:ℤ)-S.space.gradingSignature.2) := by
  rw [S.native.matched.signature]
  rfl

theorem odd_balance (S : ClassicalGroup) (h : S.sig.kind = .B) :
    ((S.space.gradingSignature.1:ℤ)-S.space.gradingSignature.2) % 2 = 1 := by
  have hs := valid S
  rw [h] at hs
  change (_ + _) % 2 = 1 at hs
  omega

include hd

theorem ordinary_vacuum (hk : S.sig.kind = ordinary γ) :
    Vacuum (src S A) (tgt S A) γ A.space.gradingSignature
      S.space.gradingSignature (root A.space A.sig.kind) (root S.space S.sig.kind) := by
  constructor
  · rw [src,signedDifference,hd,hk]
    cases γ <;> intro x
    · exact ⟨rfl,square _ .M rfl x⟩
    · exact ⟨rfl,square _ .M rfl x⟩
    · exact ⟨zpow_zero (line _ .D x),DFunLike.congr_fun (trivial _ .D (by decide)) x⟩
    · exact ⟨rfl,DFunLike.congr_fun (trivial _ .C (by decide)) x⟩
    exact ⟨zpow_zero (line _ .B x),DFunLike.congr_fun (trivial _ .B (by decide)) x⟩
  · rw [tgt,signedDifference,hk]
    cases γ <;> intro x
    · exact ⟨zpow_zero (line _ .B x),DFunLike.congr_fun (trivial _ .B (by decide)) x⟩
    · exact ⟨zpow_zero (line _ .B x),DFunLike.congr_fun (trivial _ .B (by decide)) x⟩
    · exact ⟨rfl,DFunLike.congr_fun (trivial _ .C (by decide)) x⟩
    · exact ⟨zpow_zero (line _ .D x),DFunLike.congr_fun (trivial _ .D (by decide)) x⟩
    exact ⟨rfl,square _ .M rfl x⟩
  · intro hm
    exact odd_balance A (by rw [hd,hk,hm];rfl)
  rintro (rfl|rfl) <;> exact odd_balance S hk

theorem star_vacuum (hq : quaternionic S.sig.kind) :
    StarVacuum (src S A) (tgt S A) := by
  have h := (kind A).1
  rw [hd] at h
  unfold StarVacuum src tgt
  rw [signedDifference,signedDifference,hd]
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

theorem law :
    Law (src S A) (tgt S A) (root A.space A.sig.kind) (root S.space S.sig.kind) := by
  rcases SquareRoot.kinds S.sig.kind with ⟨b,hb⟩|hq
  · exact .inl ⟨b,hb,ordinary_vacuum hd hb⟩
  refine .inr ⟨hq,star_vacuum hd hq,?_,?_⟩
  all_goals
    apply SquareRoot.trivial
    cases h : S.sig.kind <;> simp [h,quaternionic,hd,Kind.dual] at hq ⊢

omit hd

/-- A single auxiliary vacuum for all occurrences of the same real group. -/
def shared (S : ClassicalGroup) : PolarOrbit.Cover (GroupOf S) S.space where
  rep := (cover S.space S.sig.kind 0).rep
  compact := (cover S.space S.sig.kind 0).compact
  onto := (cover S.space S.sig.kind 0).onto
  vacuum :=
    { toFun := fun g ↦ root S.space S.sig.kind g⁻¹
      map_one' := by rw [inv_one,map_one]
      map_mul' := fun g h ↦ by rw [mul_inv_rev,map_mul,mul_comm] }

theorem shared_normal (S : ClassicalGroup) : Normal (shared S) (root S.space S.sig.kind) :=
  fun _ _ ↦ rfl

theorem shared_correction (S : ClassicalGroup) :
    Correction (shared S) (root S.space S.sig.kind) := by
  refine ⟨0,fun g ↦ ?_⟩
  change root S.space S.sig.kind g⁻¹ * root S.space S.sig.kind g = _
  rw [← map_mul,inv_mul_cancel,map_one,zpow_zero]

variable (a : S.CoverData)

theorem shared_covers : Covers (shared S) (compact a.standard.line) :=
  covers a.standard.line 0

abbrev index (S : ClassicalGroup) (xs : DualPart) :=
  (orbitRanks_placed S.space xs).index (shared S)

def onOrbit (xs : DualPart) {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (u : S.G →* (X →L[ℂ] X)) (w : MarkedCycle) :=
  Marked (index S xs) (shared_covers a) a.finite u (root S.space S.sig.kind) w

def interpretation (xs : DualPart) (C : InductionStep.Associated.{0} S.G) :=
  Reads (index S xs) (shared_covers a) a.finite (root S.space S.sig.kind) C

def assignment (xs : DualPart) : InductionStep.Associated.{0} S.G :=
  computed (index S xs) (shared_covers a) a.finite (shared_normal S)

theorem interpreted (xs : DualPart) : interpretation a xs (assignment a xs) :=
  reads_computed (index S xs) (shared_covers a) a.finite (shared_normal S) (shared_correction S)

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
