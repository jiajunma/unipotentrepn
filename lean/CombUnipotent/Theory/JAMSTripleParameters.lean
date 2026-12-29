import CombUnipotent.Theory.JAMSTripleStrings

/-! # Both half-neutral parameter lists at every completion of the given nilpotent -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit DualPart
open BMSZ.Theory BMSZ.Counting.DualGroup

theorem triple_packet_parameter {n : ℕ} {f : BMSZ.Counting.Roots.Family} {V : Type} [AddCommGroup
    V] [Module ℂ V] [FiniteDimensional ℂ V] {D : BMSZ.Counting.DualGroup.Model n f V} {xs :
    DualPart} (A : BMSZ.Counting.DualGroup.Triple D) (h : Rows A.E xs) :
    (∃ e : V ≃ₗ[ℂ] BMSZ.Counting.Neutral.Strings xs, ∀ (v : V) (j : Fin xs.length) (i : Fin
      (xs.get j)), e ((2 : ℂ)⁻¹ • (A.H.val v)) j i = (2 : ℂ)⁻¹ • (((Neutral.spectrum (xs.get
      j)).getD i.val 0 : ℂ) • e v j i)) ∧ (linearValues xs).Perm (xs.flatMap Neutral.spectrum) ∧
      (xs.flatMap Neutral.spectrum).Perm ((Neutral.values xs).flatMap (fun a ↦ [a, -a]) ++
      List.replicate (xs.sum % 2) 0) := by exact ⟨triple_half_coordinates A h, linear_string_spectrum xs, paired_string_spectrum xs⟩

theorem nilpotent_packet_parameter {n : ℕ} {f : BMSZ.Counting.Roots.Family} {V : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {D : BMSZ.Counting.DualGroup.Model n f V}
    {xs : DualPart} {X : BMSZ.Counting.DualGroup.lie D} (h : Rows X xs) :
    ∃ A : BMSZ.Counting.DualGroup.Triple D, A.E = X ∧ (∃ e : V ≃ₗ[ℂ]
      BMSZ.Counting.Neutral.Strings xs, ∀ (v : V) (j : Fin xs.length) (i : Fin (xs.get j)), e
      ((2 : ℂ)⁻¹ • (A.H.val v)) j i = (2 : ℂ)⁻¹ • (((Neutral.spectrum (xs.get j)).getD i.val 0 :
      ℂ) • e v j i)) ∧ (linearValues xs).Perm (xs.flatMap Neutral.spectrum) ∧ (xs.flatMap
      Neutral.spectrum).Perm ((Neutral.values xs).flatMap (fun a ↦ [a, -a]) ++ List.replicate
      (xs.sum % 2) 0) := by
  obtain ⟨A, hX, hA⟩ := BMSZ.Counting.DualGroup.rows_triple h
  exact ⟨A, hX, triple_half_coordinates A hA, linear_string_spectrum xs,
    paired_string_spectrum xs⟩

theorem linear_triple_parameter {n : ℕ} {f : BMSZ.Counting.Roots.Family} {V : Type} [AddCommGroup
    V] [Module ℂ V] [FiniteDimensional ℂ V] {D : BMSZ.Counting.DualGroup.Model n f V} {xs :
    DualPart} (A : BMSZ.Counting.DualGroup.Triple D) (h : Rows A.E xs) (hv :
    BMSZ.Counting.ComplexGroups.Valid .A n xs) :
    (linearValues xs).length = n ∧ (linearValues xs).Perm (xs.flatMap Neutral.spectrum) ∧ (∃ e :
      V ≃ₗ[ℂ] BMSZ.Counting.Neutral.Strings xs, ∀ (v : V) (j : Fin xs.length) (i : Fin (xs.get
      j)), e ((2 : ℂ)⁻¹ • (A.H.val v)) j i = (2 : ℂ)⁻¹ • (((Neutral.spectrum (xs.get j)).getD
      i.val 0 : ℂ) • e v j i)) := by exact ⟨linearValues_valid hv, linear_string_spectrum xs, triple_half_coordinates A h⟩

theorem classical_triple_parameter {s : Signature} {xs : DualPart} (ho : DualOrbit xs
    (Counting.root s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) {V : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {D : BMSZ.Counting.DualGroup.Model (s.dim
    / 2) (.classical s.kind) V} (A : BMSZ.Counting.DualGroup.Triple D) (h : Rows A.E xs) :
    (Neutral.values xs).length = s.dim / 2 ∧ (xs.flatMap Neutral.spectrum).Perm ((Neutral.values
      xs).flatMap (fun a ↦ [a, -a]) ++ List.replicate (xs.sum % 2) 0) ∧ (∃ e : V ≃ₗ[ℂ]
      BMSZ.Counting.Neutral.Strings xs, ∀ (v : V) (j : Fin xs.length) (i : Fin (xs.get j)), e
      ((2 : ℂ)⁻¹ • (A.H.val v)) j i = (2 : ℂ)⁻¹ • (((Neutral.spectrum (xs.get j)).getD i.val 0 :
      ℂ) • e v j i)) := by exact ⟨classical_parameter_length ho hd, paired_string_spectrum xs, triple_half_coordinates A h⟩

end BMSZ.Theory.Paper.JAMS.Family
