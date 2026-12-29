import CombUnipotent.Symmetric.MarkedSheetWeyl

/-! # Conjugacy of the subgroups of all adapted frames -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard _root_.BMSZ.Counting.Symmetric.Marked.Frame

variable {n : ℕ} {x y : Marked n} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {B C : Basis (Fin n) ℂ W} {G : Type*} [Group G] {ρ : G →* W ≃ₗ[ℂ] W}

theorem Frame.conjugates_iff_map (B C : Basis (Fin n) ℂ W) (ρ : G →* W ≃ₗ[ℂ] W) (g : G) :
    Conjugates B C ρ g ↔
      (lineGroup B ρ).map (MulAut.conj g).toMonoidHom = lineGroup C ρ := by
  constructor
  · intro h
    apply SetLike.ext
    intro k
    obtain ⟨l, rfl⟩ := (MulAut.conj g).surjective k
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
    exact h l
  · intro he k
    have hh := Subgroup.mem_map_equiv (K := lineGroup B ρ) (f := MulAut.conj g)
      (x := MulAut.conj g k)
    rw [he, MulEquiv.symm_apply_apply] at hh
    exact hh.symm

theorem Frame.conjugate_profile (hc : Separates C ρ)
    (ht : ∀ σ : S n, (∃ g : G, Carries B C σ (ρ g)) ↔ σ • x = y) :
    (∃ g : G, (lineGroup B ρ).map (MulAut.conj g).toMonoidHom = lineGroup C ρ) ↔
      y.profile = x.profile := by
  rw [← x.orbit_iff y, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨σ, hσ⟩ := ((conjugates_iff_map B C ρ g).mpr hg).permutation hc
    exact ⟨σ, (ht σ).mp ⟨g, hσ⟩⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨g, hg⟩ := (ht σ).mpr hσ
    exact ⟨g, (conjugates_iff_map B C ρ g).mp hg.conjugates⟩

theorem linear_conjugate_iff {q : Bool} {X : LinearData q W}
    (hb : x.LinearFrame X B) (hc : y.LinearFrame X C) :
    (∃ g : X.group, (lineGroup B X.group.subtype).map (MulAut.conj g).toMonoidHom =
        lineGroup C X.group.subtype) ↔ y.bare.profile = x.bare.profile := by
  apply Frame.conjugate_profile hc.separates
  intro σ
  exact (linear_transport_iff hb hc σ).trans ((x.bare.move_iff y.bare σ).trans
    ⟨And.left, fun h ↦ ⟨h, fun _ ↦ rfl⟩⟩).symm

theorem unitary_conjugate_iff {X : UnitaryData W}
    (hb : x.UnitaryFrame X B) (hc : y.UnitaryFrame X C) :
    (∃ g : X.group, (lineGroup B X.group.subtype).map (MulAut.conj g).toMonoidHom =
        lineGroup C X.group.subtype) ↔ hc.signed.profile = hb.signed.profile :=
  Frame.conjugate_profile hc.separates (unitary_transport_iff hb hc)

open Standard.UnitaryBlocks BMSZ.UnitaryFock.Covariant Signature

theorem sheet_conjugate_iff {g : BMSZ.UnitaryFock.GroupLabel} {B C : Basis (Fin n) ℂ (V g)}
    (hb : x.UnitaryFrame (signatureSpace g) B) (hc : y.UnitaryFrame (signatureSpace g) C) :
    (∃ k : group g, (Sheet.Lines B).map (MulAut.conj k).toMonoidHom = Sheet.Lines C) ↔
      hc.signed.profile = hb.signed.profile :=
  Frame.conjugate_profile hc.sheet_separates (sheet_transport_iff hb hc)

end BMSZ.Counting.Symmetric.Marked
