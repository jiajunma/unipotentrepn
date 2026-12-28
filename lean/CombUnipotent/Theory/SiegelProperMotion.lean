import CombUnipotent.Theory.SiegelProperDomain

/-! # Equivariance of restriction with the two translations -/

noncomputable section

namespace BMSZ.Theory.SiegelProper
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate
open SiegelHighest SiegelJet
open scoped Matrix Matrix.Norms.Operator
open SiegelRegular

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ}


variable {χ : R.native.K →* ℂ} {V : Submodule ℂ L.X}
    {f g : End ℂ L.X} {C : Components L χ}

variable {S : ScalarSection u ψ L} {m n : ℕ} {Q : Form (Fin m) b}
  {A₀ : Operators C b}


variable (E : SiegelWitt.Basis u Q)

variable (S : ScalarSection u ψ L) {W : Submodule ℂ L.X}

namespace Domain
variable {E S} (D : Domain E S C n)
include D

theorem transport (k : R.native.K) (X Y : H Q)
    (h : ∀ a, E.Z (a*k) = X.val * E.Z a * Y.val) (v : L.X) :
    restrict E S (L.τ k.val v) = SiegelRegular.left X (SiegelRegular.right Y (restrict E S v)) := by
  ext T
  change S.compact (L.τ k.val v) (lift E T) = S.compact v (lift E (X*T*Y))
  rw [SiegelBarrier.shift]
  refine SiegelRotation.constant E D.normalized _ _ ?_ _
  rw [h,image,image,mul_val,mul_val]

theorem left (X : H Q) : ∃ k : R.native.K, χ k = 1 ∧
    ∀ v, restrict E S (L.τ k.val v) = SiegelRegular.left X (restrict E S v) := by
  obtain ⟨k,hk,he⟩ := D.sheet.pair E X 1
  refine ⟨k,hk,fun v ↦ ?_⟩
  rw [D.transport k X 1 he]
  ext Y
  rw [left_apply,left_apply,right_apply,mul_one]

theorem right (Y : H Q) : ∃ k : R.native.K, χ k = 1 ∧
    ∀ v, restrict E S (L.τ k.val v) = SiegelRegular.right Y (restrict E S v) := by
  obtain ⟨k,hk,he⟩ := D.sheet.pair E 1 Y
  refine ⟨k,hk,fun v ↦ ?_⟩
  rw [D.transport k 1 Y he]
  ext X
  rw [left_apply,one_mul]

theorem both (hv : StableUnder L χ V) : Both (portion E S V) := by
  constructor
  · intro X
    obtain ⟨k,hk,he⟩ := D.left X
    rintro _ ⟨v,hm,rfl⟩
    exact ⟨_,hv k hk v hm,he v⟩
  intro Y
  obtain ⟨k,hk,he⟩ := D.right Y
  rintro _ ⟨v,hm,rfl⟩
  exact ⟨_,hv k hk v hm,he v⟩

theorem primary : StableUnder L χ C.primary := by
  intro k hk v hv
  apply (D.support _).mpr
  intro a ha
  rw [SiegelBarrier.shift]
  exact (D.support _).mp hv _ (by rw [map_mul,hk,mul_one]; exact ha)

theorem preimage {T : Submodule ℂ (H Q → ℂ)} (h : Both T) :
    StableUnder L χ (C.primary ⊓ T.comap (restrict E S)) := by
  intro k hk v hv
  refine ⟨D.primary k hk v hv.1,?_⟩
  obtain ⟨X,Y,he⟩ := D.sheet.factors E k hk
  change restrict E S (L.τ k.val v) ∈ T
  rw [D.transport k X Y he]
  exact h.1 _ _ (h.2 _ _ hv.2)

end Domain

end BMSZ.Theory.SiegelProper
