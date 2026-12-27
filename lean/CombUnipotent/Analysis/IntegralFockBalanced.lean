import CombUnipotent.Analysis.IntegralFockMate

/-! # Actual normalized dual pairs for every balanced native pair -/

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

omit [IsTopologicalGroup K] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [IsTopologicalGroup L] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] in
include R in
theorem one_balanced : a.p = a.q ∨ s.p = s.q := by
  rcases C.d_cases with h | h
  · right
    have h' : D.d = -1 := R.howe.d_eq.trans (congrArg Neg.neg h)
    have e := D.gradingSignature_eq_of_d_neg h'
    rw [Y.matched.signature] at e
    exact e
  left
  have e := C.gradingSignature_eq_of_d_neg h
  rw [X.matched.signature] at e
  exact e

/-- At most one equation is still required. -/
def Remaining : Prop :=
  (s.p ≠ s.q → ∃ u : R.first.Split, ∀ g ∈ Kernel.compact X.defining.data.rep,
    (u.z g : ℂ) = A.value g ^ (-exponent a.kind (imbalance s))) ∧
  (a.p ≠ a.q → ∃ v : R.last.Split, ∀ b ∈ Kernel.compact Y.defining.data.rep,
    (v.z b : ℂ) = B.value b ^ exponent s.kind (imbalance a))

include hf hf' in
theorem remaining_iff :
    (∃ P : Oscillator (G × H) l, Nonempty (DualPair X.defining Y.defining P) ∧ Normalized P A B) ↔
      Remaining R A B := by
  rw [R.scalar_iff X.defining_surj]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun _ ↦ h,fun _ ↦ k⟩
  rintro ⟨h,k⟩
  constructor
  · by_cases he : s.p = s.q
    · obtain ⟨u,hu⟩ := first_trivial R hf he
      exact ⟨u,fun g _ ↦ by rw [hu,Circle.coe_one,exponent_balanced _ he,neg_zero,zpow_zero]⟩
    exact h he
  by_cases he : a.p = a.q
  · obtain ⟨v,hv⟩ := last_trivial R hf' he
    exact ⟨v,fun g _ ↦ by rw [hv,Circle.coe_one,exponent_balanced _ he,zpow_zero]⟩
  exact k he

include hf hf' in
theorem balanced_oscillator (hd : s.kind = a.kind.dual) (ha : a.p = a.q) (hs : s.p = s.q) :
    ∃ (l : ℕ) (P : Oscillator (G × H) l),
      Nonempty (DualPair X.defining Y.defining P) ∧ Normalized P A B := by
  obtain ⟨n,⟨T⟩⟩ := X.motion_exists Y hd
  exact ⟨n,(remaining_iff T hf hf' A B).mpr
    ⟨fun hn ↦ False.elim (hn hs),fun hn ↦ False.elim (hn ha)⟩⟩

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
