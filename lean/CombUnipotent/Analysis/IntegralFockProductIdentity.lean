import CombUnipotent.Analysis.IntegralFockNativeTest

/-! # The normalized oscillator problem as a single explicit product test -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic Symplectic.Two

universe w

variable {G H K L : Type*} [Group G] [Group H] [Group K] [Group L]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
  {V W : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {M : C.MatrixModel K} {N : D.MatrixModel L}
  {a s : Signature} {X : Extension G M a} {Y : Extension H N s} {l : ℕ}
  (R : DualMotion X.defining Y.defining l)
  [IsTopologicalGroup K] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [IsTopologicalGroup L] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  (hf : (X.cover.proj.ker : Set G).Finite) (hf' : (Y.cover.proj.ker : Set H).Finite)
  (A : CompactLine X.defining) (B : CompactLine Y.defining)

/-- A fixed identity in the known positive-vacuum multiplier, needed only
on the factor with unbalanced mate. -/
def ProductIdentity : Prop :=
  (s.p ≠ s.q → R.first.CompactTest X.inverterLift
    (fun g ↦ A.value g ^ (-exponent a.kind (imbalance s)))) ∧
  (a.p ≠ a.q → R.last.CompactTest Y.inverterLift
    (fun g ↦ B.value g ^ exponent s.kind (imbalance a)))

include hf hf' in
theorem product_iff :
    (∃ P : Oscillator (G × H) l, Nonempty (DualPair X.defining Y.defining P) ∧ Normalized P A B) ↔
      ProductIdentity R A B := by
  rw [remaining_iff R hf hf' A B,Remaining,ProductIdentity,← X.split_test _ R.first_unitary,
    ← Y.split_test _ R.last_unitary]

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
