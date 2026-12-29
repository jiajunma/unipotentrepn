import CombUnipotent.Theory.JAMSProjectionSigns

/-! # The unique nonidentity elements and their actions in both covers -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.Symplectic.Two BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Orbit

theorem metaplectic_deck_unique {s : Signature} (hm : s.kind = .M) :
    ∃! g : (standardGroup s).G, (standardGroup s).native.cover.proj g = 1 ∧ g ≠ 1 := by
  obtain ⟨z, hz, hn⟩ := metaplectic_sign_exists hm
  have hp := (native_projection_kernel_iff s z).mp hz
  refine ⟨z, ⟨hp, hn⟩, ?_⟩
  intro g hg
  exact (standardGroup_cover s).other hg.1 hp hg.2 hn

theorem classical_genuine_iff {s : Signature} (X : Action (standardGroup s).G) :
    Genuine (standardGroup s).native.defining (operators X) ↔ (s.kind = .M → ∃ g :
      (standardGroup s).G, (standardGroup s).native.cover.proj g = 1 ∧ g ≠ 1 ∧ ∀ v, X.act g v =
      -v) := by
  constructor
  · intro h hm
    obtain ⟨g, hg, hn⟩ := metaplectic_sign_exists hm
    refine ⟨g, (native_projection_kernel_iff s g).mp hg, hn, ?_⟩
    exact h (by rw [standardGroup_sig]; exact hm) g hg hn
  · intro h hm g hg hn
    obtain ⟨z, hz, hne, hs⟩ := h (by simpa only [standardGroup_sig] using hm)
    have hgz : g = z :=
      (standardGroup_cover s).other ((native_projection_kernel_iff s g).mp hg) hz hn hne
    rw [hgz]
    exact hs

theorem unitary_deck_unique (z : Signs) :
    ∃! g : Unitary true z, UnitaryFock.Covariant.Signature.projection (true,z) g = 1 ∧ g ≠ 1 := by
  refine ⟨TypeAPacket.centerSign z, ⟨(unitary_projection_deck _).mpr (Or.inr rfl), unitary_sign_ne z⟩, ?_⟩
  intro g hg
  exact ((unitary_projection_deck g).mp hg.1).resolve_left hg.2

theorem unitary_genuine_iff {cv : Bool} {z : Signs} (X : Action (Unitary cv z)) :
    (TypeAPacket.unitary (MulEquiv.refl (Unitary cv z))).Genuine X ↔ (cv = true → ∃ g : Unitary
      cv z, UnitaryFock.Covariant.Signature.projection (cv,z) g = 1 ∧ g ≠ 1 ∧ ∀ v, X.act g v =
      -v) := by
  cases cv with
  | false =>
      constructor
      · intro _
        intro ht
        cases ht
      · intro _
        exact TypeAPacket.linear_genuine (MulEquiv.refl (Unitary false z)) X
  | true =>
      constructor
      · intro h
        intro _
        refine ⟨TypeAPacket.centerSign z, ?_, unitary_sign_ne z, ?_⟩
        · exact (unitary_projection_deck _).mpr (Or.inr rfl)
        · have h' := (TypeAPacket.cover_genuine (MulEquiv.refl (Unitary true z)) X).mp h
          simpa using h'
      · intro h
        apply (TypeAPacket.cover_genuine (MulEquiv.refl (Unitary true z)) X).mpr
        obtain ⟨g, hg, hn, hv⟩ := h rfl
        have hgc : g = TypeAPacket.centerSign z :=
          ((unitary_projection_deck g).mp hg).resolve_left hn
        rw [hgc] at hv
        simpa using hv

end BMSZ.Theory.Paper.JAMS.Family
