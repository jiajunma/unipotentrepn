import CombUnipotent.Theory.JAMSPieceCalculations

/-! # Finite Lie pieces at the half-neutral parameter -/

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

theorem classical_finite_each_piece {s : Signature} {xs : DualPart} {X : Action (standardGroup
    s).G} (h : SpecialClassical s xs X) (hf : FiniteDimensional ℂ X.V) {b : BasisAt s} (hb :
    Adapted b) {d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ X.V} (ht : Differentiates
    (classicalMatrix b) X d) :
    Killed (Neutral.values xs) d ∧ FormFinitePiece d := by
  letI : Nontrivial X.V := h.2.2.2.1.1
  letI : FiniteDimensional ℂ X.V := hf
  exact ⟨classical_killed_each_derivative h hb ht, form_piece_top d⟩

theorem classical_orthogonal_plane {s : Signature} {xs : DualPart} (ho : DualOrbit xs
    (Counting.root s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) (hf : family s.kind =
    .orthogonal) (hn : s.dim = 2) :
    xs = principalRows (s.dim / 2) (.classical s.kind) ∧ (s.kind ≠ .M ∨ s.dim = 0) := by
  apply (classical_scalar_extremal ho hd).mp
  rw [hf]
  exact orthogonal_small_scalar (n := s.dim) (by omega) (Neutral.values xs)

theorem classical_other_quadratic_injective {s : Signature} {xs : DualPart} (ho : DualOrbit xs
    (Counting.root s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) {V : Type}
    [AddCommGroup V] [Module ℂ V] {d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ V} (hk : Killed
    (Neutral.values xs) d) (hc : xs ≠ principalRows (s.dim / 2) (.classical s.kind) ∨ (s.kind = .M
    ∧ 0 < s.dim)) :
    Function.Injective (d (formQuadratic (signature_classicalSize s))) := by
  have hn : formScalar (family s.kind) s.dim (Neutral.values xs) ≠ 0 := by
    intro e
    have hh := (classical_scalar_negative_iff ho hd).mpr hc
    rw [e, Complex.zero_re] at hh
    exact (lt_irrefl _ hh)
  intro x y he
  rw [classical_quadratic_scalar ho hd hk x, classical_quadratic_scalar ho hd hk y] at he
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp (show formScalar (family s.kind) s.dim (Neutral.values xs) • (x - y) = 0 by
    rw [smul_sub, he, sub_self])).resolve_left hn

theorem classical_other_quadratic_surjective {s : Signature} {xs : DualPart} (ho : DualOrbit xs
    (Counting.root s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) {V : Type}
    [AddCommGroup V] [Module ℂ V] {d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ V} (hk : Killed
    (Neutral.values xs) d) (hc : xs ≠ principalRows (s.dim / 2) (.classical s.kind) ∨ (s.kind = .M
    ∧ 0 < s.dim)) :
    Function.Surjective (d (formQuadratic (signature_classicalSize s))) := by
  let z := formScalar (family s.kind) s.dim (Neutral.values xs)
  have hn : z ≠ 0 := by
    intro e
    have hh : z.re < 0 := (classical_scalar_negative_iff ho hd).mpr hc
    rw [e, Complex.zero_re] at hh
    exact lt_irrefl _ hh
  intro v
  refine ⟨z⁻¹ • v, ?_⟩
  rw [classical_quadratic_scalar ho hd hk]
  exact smul_inv_smul₀ hn v

theorem classical_parameter_finite {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G}
    (h : SpecialClassical s xs X) (hc : xs = principalRows (s.dim / 2) (.classical s.kind) ∧
    (s.kind ≠ .M ∨ s.dim = 0)) :
    FiniteDimensional ℂ X.V := by
  obtain ⟨rfl, hm | hd⟩ := hc
  · exact principal_classical_finite hm h
  · exact compact_classical_finite s (rank_zero_of_dim_zero hd) _ X h

theorem classical_parameter_unitary {s : Signature} {xs : DualPart} {X : Action (standardGroup
    s).G} (h : SpecialClassical s xs X) (hc : xs = principalRows (s.dim / 2) (.classical s.kind) ∧
    (s.kind ≠ .M ∨ s.dim = 0)) :
    Unitarizable X := by
  obtain ⟨rfl, hm | hd⟩ := hc
  · exact principal_classical_unitary s hm X h
  · exact compact_classical s (rank_zero_of_dim_zero hd) _ X h

theorem classical_parameter_weight_zero {s : Signature} {xs : DualPart} (hc : xs = principalRows
    (s.dim / 2) (.classical s.kind) ∧ (s.kind ≠ .M ∨ s.dim = 0)) :
    ∀ x : (family s.kind).Lie s.dim, Family.weight (Neutral.values xs) x = 0 := by
  obtain ⟨hxs, h⟩ := hc
  rw [hxs]
  rcases h with hm | hd
  · exact principal_weight_zero s hm
  · exact zero_dimension_weight hd _

theorem classical_piece_parameter {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) {V : Type} [AddCommGroup V] [Module
    ℂ V] {d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ V} (hk : Killed (Neutral.values xs) d) (hp
    : FormFinitePiece d) :
    xs = principalRows (s.dim / 2) (.classical s.kind) ∧ (s.kind ≠ .M ∨ s.dim = 0) := by
  apply (classical_scalar_extremal ho hd).mp
  by_cases hh : family s.kind = .orthogonal ∧ s.dim = 2
  · have hd2 := hh.2
    rw [hh.1]
    exact orthogonal_small_scalar (n := s.dim) (by omega) (Neutral.values xs)
  · have hne : family s.kind = .orthogonal → s.dim ≠ 2 := fun he hm ↦ hh ⟨he, hm⟩
    exact form_piece_scalar_sign (signature_classicalSize s) hne _ (classical_quadratic_scalar ho hd hk) hp

theorem classical_rank_zero_piece {s : Signature} {xs : DualPart} {X : Action (standardGroup s).G}
    (h : SpecialClassical s xs X) (hr : s.rank = 0) :
    ClassicalFinitePiece s xs X := by exact classical_piece_of_finite h (compact_classical_finite s hr xs X h)

theorem classical_zero_weight_piece {s : Signature} {xs : DualPart} (ho : DualOrbit xs
    (Counting.root s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) (hw : ∀ x : (family
    s.kind).Lie s.dim, Family.weight (Neutral.values xs) x = 0) {V : Type} [AddCommGroup V] [Module
    ℂ V] [Nontrivial V] {d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ V} (hk : Killed
    (Neutral.values xs) d) :
    FormFinitePiece d := by
  have hz := (classical_zero_weight_action ho hd hw d).mp hk
  exact form_piece_of_zero hz

end BMSZ.Theory.Paper.JAMS.Family
