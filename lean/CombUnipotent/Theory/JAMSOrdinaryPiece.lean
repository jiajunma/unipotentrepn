import CombUnipotent.Theory.JAMSMinorTransfer
import CombUnipotent.Theory.JAMSFiniteCompactPiece
import CombUnipotent.Theory.JAMSOrdinaryPair
import CombUnipotent.Theory.JAMSOrdinaryCompactPair
import CombUnipotent.Theory.JAMSMultirow

/-! # The common finite piece and the two circle returns -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest

theorem ordinary_extract_pair {V : Type} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V) {E F :
    Module.End ℂ V} (hD : ∀ v ∈ S, (E - F) v ∈ S) (hI : ∀ v ∈ S, ((Complex.I : ℂ) • (E + F)) v ∈ S)
    :
    (∀ v ∈ S, (E) v ∈ S) ∧ (∀ v ∈ S, (F) v ∈ S) := by
  have h (v : V) (hv : v ∈ S) : E v ∈ S ∧ F v ∈ S :=
    recover_pair_in_span S (E v) (F v) (by simpa using hD v hv) (by simpa using hI v hv)
  exact ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩

theorem ordinary_flow_on_piece {z : Signs} {X : Action (Unitary false z)} (S : Submodule ℂ X.V) (h
    : ∀ (u : ℝ → X.V →L[ℂ] X.V) (A : Module.End ℂ X.V), WeakFlow u A → (∀ t, ∃ k, u t = operators X
    (includeCompact (false, z) k)) → ∀ x ∈ S, A x ∈ S) :
    ∀ (A : Module.End ℂ X.V) (p : Prop), OrdinaryFlow X A p → ∀ x ∈ S, A x ∈ S := by
  intro A p hA
  obtain ⟨c, _, hc, hw, _⟩ := hA
  refine h _ _ hw ?_
  intro t
  obtain ⟨k, hk⟩ := hc t
  exact ⟨k, congrArg (operators X) hk⟩

theorem ordinary_flow_return {z : Signs} {X : Action (Unitary false z)} {A : Module.End ℂ X.V} (hA
    : OrdinaryFlow X A True) :
    ∃ u : ℝ → X.V →L[ℂ] X.V, WeakFlow u A ∧ ∀ v, u (2 * Real.pi) v = v := by
  obtain ⟨c, _, _, h, hr⟩ := hA
  refine ⟨fun t ↦ operators X (c t), h, ?_⟩
  intro v
  change operators X (c (2 * Real.pi)) v = v
  rw [hr trivial, map_one]
  rfl

theorem ordinary_remove_phase {V : Type} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V) {A :
    Module.End ℂ V} (hI : ∀ v ∈ S, ((Complex.I : ℂ) • A) v ∈ S) :
    ∀ v ∈ S, (A) v ∈ S := by
  intro v hv
  have hh := S.smul_mem (Complex.I)⁻¹ (hI v hv)
  change Complex.I⁻¹ • (Complex.I • A v) ∈ S at hh
  rw [inv_smul_smul₀ Complex.I_ne_zero] at hh
  exact hh

theorem ordinary_root_product {z : Signs} {X : Action (Unitary false z)} {d : Family.linear.U (z.1
    + z.2) →ₐ[ℂ] Module.End ℂ X.V} [Nontrivial X.V] (hn : 3 ≤ z.1+z.2) (hk : Family.Killed
    (linearValues [z.1+z.2-1,1]) d) (i j : Fin (z.1+z.2)) (hij : i ≠ j) :
    d (generator i j) * d (generator j i) = (d (generator i i) - (1/2 : ℂ) • 1) * (d (generator
      j j) + (1/2 : ℂ) • 1) := by
  exact minor_reverse_product (killed_minor (by omega) hk) hij

theorem ordinary_special_pair {z : Signs} {X : Action (Unitary false z)} (hn : 3 ≤ z.1+z.2) (h :
    SpecialUnitary false z [z.1+z.2-1,1] X) :
    ∃ d : Family.linear.U (z.1+z.2) →ₐ[ℂ] Module.End ℂ X.V, TypeACW unitaryMatrix X d ∧
      Family.Killed (linearValues [z.1+z.2-1,1]) d ∧ ∃ i j : Fin (z.1+z.2), i ≠ j ∧ OrdinaryFlow
      X ((Complex.I : ℂ) • d (generator i i)) True ∧ OrdinaryFlow X ((Complex.I : ℂ) • d
      (generator j j)) True ∧ OrdinaryFlow X (d (generator i j) - d (generator j i)) False ∧
      OrdinaryFlow X ((Complex.I : ℂ) • (d (generator i j) + d (generator j i))) False := by
  obtain ⟨d, hc, hd, hk⟩ := h.1.2.2
  obtain ⟨i, j, hij, _, hi, hj, hs, ht⟩ := ordinary_compact_pair hn hd
  exact ⟨d, hc, hk, i, j, hij, hi, hj, hs, ht⟩

theorem ordinary_finite_piece {z : Signs} {X : Action (Unitary false z)} {d : Family.linear.U (z.1
    + z.2) →ₐ[ℂ] Module.End ℂ X.V} [Nontrivial X.V] (hc : TypeACW unitaryMatrix X d) :
    ∃ S : Submodule ℂ X.V, Nontrivial S ∧ FiniteDimensional ℂ S ∧ (∀ (u : ℝ → X.V →L[ℂ] X.V) (A
      : Module.End ℂ X.V), WeakFlow u A → (∀ t, ∃ k, u t = operators X (includeCompact (false,
      z) k)) → ∀ x ∈ S, A x ∈ S) := by
  letI : PolynormableSpace ℂ X.V := hc.1
  letI : FirstCountableTopology X.V := hc.2.1
  let I := BMSZ.UnitaryFock.Covariant.Signature.Axis (false, z)
  haveI : SecondCountableTopology (Matrix I I ℂ) :=
    inferInstanceAs (SecondCountableTopology (I → I → ℂ))
  haveI : SecondCountableTopology (Matrix I I ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  haveI : SecondCountableTopology (Matrix I I ℂ)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  haveI : SecondCountableTopology ℂᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  haveI : SecondCountableTopology ℂˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  haveI : SecondCountableTopology ↥(compactPart (false, z)) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  letI : CompactSpace ↥(compactPart (false, z)) := compact_part_compact (false, z)
  obtain ⟨S, hN, hF, _, hA⟩ := finite_compact_piece X (includeCompact (false, z))
    ‹Nontrivial X.V› hc.2.2.1
    (fun v ↦ (hc.2.2.2.1 v).comp (include_continuous (false, z)))
  exact ⟨S, hN, hF, hA⟩

end BMSZ.Theory.Paper.JAMS
