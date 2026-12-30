import CombUnipotent.Theory.JAMSFormPiece

/-! # The sign, equality cases and finite-dimensional witnesses for classical parameters -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Theory.UnitaryLift BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Counting.Roots (principalRows)
open DualPart (orbitDim)

theorem classical_killed_each_derivative {s : Signature} {xs : DualPart} {X : Action (standardGroup
    s).G} (h : SpecialClassical s xs X) {b : BasisAt s} (hb : Adapted b) {d : (family s.kind).U
    s.dim →ₐ[ℂ] Module.End ℂ X.V} (ht : Differentiates (classicalMatrix b) X d) :
    Killed (Neutral.values xs) d := by
  obtain ⟨_, _, _, _, _, D, hD, hk⟩ := (specialClassical_at_basis hb xs X).mp h
  have hc := h.2.2.1
  rw [classical_derived_unique hb (X := X) hc.toSmoothModerate hD] at hk
  rw [classical_derived_unique hb (X := X) hc.toSmoothModerate ht]
  exact hk

theorem classical_piece_of_finite {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G}
    (h : SpecialClassical s xs X) (hf : FiniteDimensional ℂ X.V) :
    ClassicalFinitePiece s xs X := by
  rcases h with ⟨_, _, _, hs, _, b, d, hb, hder, hk⟩
  letI : Nontrivial X.V := hs.1
  letI : FiniteDimensional ℂ X.V := hf
  exact ⟨b, d, hb, hder, hk, ⊤, top_ne_bot, inferInstance, fun _ _ _ ↦ Submodule.mem_top⟩

theorem classical_piece_subspace {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G}
    (h : SpecialClassical s xs X) (hp : ClassicalFinitePiece s xs X) :
    ∃ (b : BasisAt s) (d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ X.V) (S : Submodule ℂ
      X.V), Adapted b ∧ Differentiates (classicalMatrix b) X d ∧ Killed (Neutral.values xs) d ∧
      S ≠ ⊥ ∧ FiniteDimensional ℂ S ∧ (∀ x : (family s.kind).Lie s.dim, ∀ v ∈ S, d (ι ℂ x) v ∈
      S) ∧ ∀ v ∈ S, d (formQuadratic (signature_classicalSize s)) v = formScalar (family s.kind)
      s.dim (Neutral.values xs) • v := by
  obtain ⟨b, d, hb, ht, hk, S, hn, hf, hi⟩ := hp
  exact ⟨b, d, S, hb, ht, hk, hn, hf, hi, fun v _ ↦ classical_quadratic_scalar h.1 h.2.1 hk v⟩

theorem classical_scalar_extremal {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) :
    0 ≤ (formScalar (family s.kind) s.dim (Neutral.values xs)).re ↔ xs = principalRows (s.dim /
      2) (.classical s.kind) ∧ (s.kind ≠ .M ∨ s.dim = 0) := by
  rw [form_scalar_nonnegative_iff]
  exact classical_norm_extremal ho hd

theorem classical_scalar_negative_iff {s : Signature} {xs : DualPart} (ho : DualOrbit xs
    (Counting.root s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) :
    (formScalar (family s.kind) s.dim (Neutral.values xs)).re < 0 ↔ xs ≠ principalRows (s.dim /
      2) (.classical s.kind) ∨ (s.kind = .M ∧ 0 < s.dim) := by
  rw [← not_le, form_scalar_nonnegative_iff, not_le]
  exact classical_norm_strict ho hd

theorem classical_scalar_nonpositive {s : Signature} {xs : DualPart} (ho : DualOrbit xs
    (Counting.root s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) :
    (formScalar (family s.kind) s.dim (Neutral.values xs)).re ≤ 0 := by
  rw [form_scalar_real]
  apply div_nonpos_of_nonpos_of_nonneg
  · apply sub_nonpos.mpr
    exact_mod_cast classical_norm_le ho hd
  · norm_num

theorem classical_scalar_zero_iff {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) :
    formScalar (family s.kind) s.dim (Neutral.values xs) = 0 ↔ xs = principalRows (s.dim / 2)
      (.classical s.kind) ∧ (s.kind ≠ .M ∨ s.dim = 0) := by
  rw [formScalar, div_eq_zero_iff]
  simp only [show (2 : ℂ) ≠ 0 by norm_num, or_false, sub_eq_zero, Int.cast_inj]
  exact classical_norm_rigidity ho hd

theorem classical_witness_scalar {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G}
    (h : SpecialClassical s xs X) {d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ X.V} (hk : Killed
    (Neutral.values xs) d) :
    d (formQuadratic (signature_classicalSize s)) = algebraMap ℂ (Module.End ℂ X.V) (formScalar
      (family s.kind) s.dim (Neutral.values xs)) := by
  apply LinearMap.ext
  intro v
  rw [classical_quadratic_scalar h.1 h.2.1 hk v, Algebra.algebraMap_eq_smul_one]
  simp

theorem classical_zero_weight_action {s : Signature} {xs : DualPart} (ho : DualOrbit xs
    (Counting.root s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) (hw : ∀ x : (family
    s.kind).Lie s.dim, Family.weight (Neutral.values xs) x = 0) {V : Type} [AddCommGroup V] [Module
    ℂ V] (d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ V) :
    Killed (Neutral.values xs) d ↔ ∀ x : (family s.kind).Lie s.dim, d (ι ℂ x) = 0 := by
  exact (signature_orbitIdeal_iff ho hd d).trans (signature_zero_ideal_iff ho hd hw d)

theorem form_piece_of_zero {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] {d : f.U n →ₐ[ℂ] Module.End ℂ V} (hz : ∀ x : f.Lie n, d (ι ℂ x) = 0) :
    FormFinitePiece d := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨Submodule.span ℂ ({v} : Set V), ?_, ?_, ?_⟩
  · intro hS
    have hm : v ∈ Submodule.span ℂ ({v} : Set V) :=
      Submodule.subset_span (Set.mem_singleton v)
    rw [hS, Submodule.mem_bot] at hm
    exact hv hm
  · exact Module.Finite.span_of_finite ℂ (Set.finite_singleton v)
  · intro x w hw
    rw [hz x, LinearMap.zero_apply]
    exact Submodule.zero_mem _

theorem form_piece_scalar_sign {f : Family} {n : ℕ} (hc : classicalSize f n) (hp : f = .orthogonal
    → n ≠ 2) {V : Type} [AddCommGroup V] [Module ℂ V] {d : f.U n →ₐ[ℂ] Module.End ℂ V} (z : ℂ) (hz
    : ∀ v, d (formQuadratic hc) v = z • v) (hs : FormFinitePiece d) :
    0 ≤ z.re := by
  obtain ⟨S, hne, hfin, hi⟩ := hs
  letI : FiniteDimensional ℂ S := hfin
  exact form_subspace_nonnegative hc hp d z hz S hne hi

theorem form_piece_top {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    [FiniteDimensional ℂ V] (d : f.U n →ₐ[ℂ] Module.End ℂ V) :
    FormFinitePiece d := by exact ⟨⊤, top_ne_bot, inferInstance, fun _ _ _ ↦ Submodule.mem_top⟩

theorem orthogonal_small_scalar {n : ℕ} (hn : n ≤ 2) (l : List ℤ) :
    0 ≤ (formScalar .orthogonal n l).re := by
  rw [form_scalar_nonnegative_iff, orthogonal_small_square hn]
  exact Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)

theorem principal_classical_finite {s : Signature} (hm : s.kind ≠ .M) {X : Action (standardGroup
    s).G} (h : SpecialClassical s (principalRows (s.dim / 2) (.classical s.kind)) X) :
    FiniteDimensional ℂ X.V := by
  rcases (principal_special_iff s hm X).mp h with ⟨hs, ⟨hc, hz⟩⟩
  obtain ⟨b, hb⟩ := adapted_exists s
  exact native_zero_finite hb (X := X) hc.toSmoothModerate (hz b hb) hs

theorem rank_zero_of_dim_zero {s : Signature} (h : s.dim = 0) :
    s.rank = 0 := by
  unfold Signature.dim at h
  have hp : s.p = 0 := by omega
  have hq : s.q = 0 := by omega
  unfold Signature.rank
  cases e : s.kind <;> simp [e, hp, hq]

theorem zero_dimension_weight {s : Signature} (h : s.dim = 0) (xs : DualPart) (x : (family
    s.kind).Lie s.dim) :
    Family.weight (Neutral.values xs) x = 0 := by
  unfold Family.weight
  apply Finset.sum_eq_zero
  intro i _
  have hi := i.isLt
  omega

end BMSZ.Theory.Paper.JAMS.Family
