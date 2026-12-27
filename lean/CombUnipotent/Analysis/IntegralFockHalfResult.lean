import CombUnipotent.Analysis.IntegralFockHalfSplitting

/-! # Normalized oscillator existence for all matched native classical pairs -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic Symplectic.Two
open SectionTen.Moment.Fock.Schrodinger.Half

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

include hf hf' in
theorem product_identity (ht : Fock.Matching a s) : ProductIdentity R A B :=
  (product_iff R hf hf' A B).mp ((remaining_iff R hf hf' A B).mpr
    ⟨first_split R hf A ht,last_split R hf' B ht⟩)

include hf hf' in
theorem normalized_motion (ht : Fock.Matching a s) :
    ∃ P, Implements R.basis X.defining.data.rep Y.defining.data.rep P ∧ Normalized P A B := by
  rw [R.normalized_iff X.defining_surj,← R.scalar_iff X.defining_surj,product_iff R hf hf']
  exact product_identity R hf hf' A B ht

theorem matching_copies (ht : Fock.Matching a s) : a.copies = s.copies := by
  rcases ht with h|⟨h,k⟩|⟨h,k⟩
  · exact dual_copies h
  · simp [Signature.copies,h,k]
  simp [Signature.copies,h,k]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [IsTopologicalGroup K] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [IsTopologicalGroup L] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] in
theorem matching_howe (p : Polar.Lie.Matched C a) (q : Polar.Lie.Matched D s)
    (ht : Fock.Matching a s) : C.IsHoweDual D := by
  rcases ht with h|⟨h,k⟩|⟨h,k⟩
  · exact matched_dual q p (.inl h)
  · exact matched_dual q p (.inr (by rw [h,k]; rfl))
  exact (matched_dual p q (.inr (by rw [h,k]; rfl))).symm

include hf hf' in
theorem prescribed_oscillator (ht : Fock.Matching a s)
    {h : C.IsHoweDual D} (F : Symplectic.Adapted (C.howeSpace D h) l) :
    ∃ P, Implements F X.defining.data.rep Y.defining.data.rep P ∧ Normalized P A B :=
  normalized_motion (X.motion Y (matching_copies ht) F) hf hf' A B ht

include hf hf' in
theorem normalized_oscillator (ht : Fock.Matching a s) :
    ∃ (l : ℕ) (P : Oscillator (G × H) l),
      Nonempty (DualPair X.defining Y.defining P) ∧ Normalized P A B := by
  have h := matching_howe X.matched Y.matched ht
  obtain ⟨l,⟨F⟩⟩ := matched_adapted X.matched Y.matched h
  obtain ⟨P,hp,hn⟩ := prescribed_oscillator hf hf' A B ht F
  exact ⟨l,P,⟨⟨h,F,hp⟩⟩,hn⟩

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
