import CombUnipotent.Theory.JAMSCompact

/-! # Cartan coordinates and compact actions on the classical rows -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.CompactRow
open BMSZ BMSZ.Theory BMSZ.Theory.Paper.JAMS BMSZ.Orbit BMSZ.Analysis
open BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup BMSZ.Theory.UnitaryLift

theorem rank_zero_iff (s : Signature) :
    s.rank = 0 ↔ s.p = 0 ∨ s.q = 0 ∨ (s.kind = .Dstar ∧ s.p = 1) := by
  rcases s with ⟨k, p, q, h⟩
  cases k <;> simp [Signature.rank, RootDensity.Valid] at h ⊢ <;> omega

theorem coord_vanishes (S : ClassicalGroup) (h : S.sig.rank = 0) (g : S.G) :
    S.native.coord g = 0 := by
  funext i
  exfalso
  have hi := i.isLt
  omega

theorem compact_preimage_iff (S : ClassicalGroup) (g : S.G) :
    S.native.coord g = 0 ↔ g ∈ S.native.K := by exact S.matrix.coord_zero S.sig S.native.matched.fits (S.native.cover.proj g)

theorem compact_of_full_subgroup {G : Type} [Group G] [TopologicalSpace G] (K : Subgroup G)
    [CompactSpace K] (h : ∀ g : G, g ∈ K) :
    CompactSpace G := by
  have hs : Function.Surjective (fun x : K ↦ (x : G)) := fun g ↦ ⟨⟨g, h g⟩, rfl⟩
  exact hs.compactSpace continuous_subtype_val

theorem unitary_on_compact_classical (s : Signature) [CompactSpace (standardGroup s).G]
    (xs : DualPart) (X : Action (standardGroup s).G) (h : SpecialClassical s xs X) :
    Unitarizable X := by
  rcases h with ⟨_, _, hc, hs, _⟩
  letI : PolynormableSpace ℂ X.V := hc.poly
  letI : FirstCountableTopology X.V := hc.count
  exact CompactRow.compact_image_unitary X (MonoidHom.id (standardGroup s).G) hs hc.complete
    (fun v ↦ hc.strong v) (fun g ↦ ⟨g, rfl⟩)

end BMSZ.Theory.Paper.JAMS.CompactRow
