import CombUnipotent.Theory.PrincipalFlagImage

/-! # Characterization of the two inducing characters by restriction and matrix unipotence -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

namespace Projection
variable {P H : Type} [Group P] [Group H] {ι : H →* P} (p : Projection ι)

theorem determine (χ φ : P →* ℂ) (ψ : H →* ℂ) (h : ψ.comp p.torus = φ) :
    χ = φ ↔ χ.comp ι = ψ ∧ ∀ u : p.kernel, χ u.val = 1 := by
  constructor
  · rintro rfl
    have he : χ.comp ι = ψ := by
      apply MonoidHom.ext
      intro a
      rw [← h,MonoidHom.comp_apply,MonoidHom.comp_apply,p.restricts]
    exact ⟨he,(p.inflated χ).mpr (by rw [he,h])⟩
  rintro ⟨he,hk⟩
  exact ((p.inflated χ).mp hk).symm.trans (by rw [he,h])

end Projection

open Analysis (Kind)
open Counting Counting.BlockSigns Orbit
open Analysis.SectionTen.InductionStep
open FineMatrix.Native (restricted full character)
variable {xs : DualPart} {s : Kind} {S : ClassicalGroup} (d : S.CoverData)

theorem ordinary_character (hm : S.sig.kind ≠ .M)
    {F : Frame S.space (nb xs s)} (B : OrthogonalCartan.Basis F (OrthogonalCartan.spare s))
    (e : Fin (nb xs s) ≃ Slots (bad xs s)) (h : DualOrbit xs (root s))
    (a : Bad.PAP (badDiagram h) s) (χ : minimal (restricted S) F e →* ℂ) :
    χ = FineRefine.split (restricted S) h a F e ↔
      χ.comp (OrthogonalCartan.refined d hm B e) = OrthogonalCartan.inducing d hm B e h a ∧
      ∀ g : minimal (restricted S) F e,
        IsNilpotent (((restricted S).act g.val).val.toLinearMap - 1) → χ g = 1 := by
  rw [(Ordinary.cartan d hm B e).determine _ _ _ (Ordinary.inflation d hm B e h a)]
  have hr : OrthogonalCartan.spare s ≤ 1 :=
    (OrthogonalCartan.spare_cases s).elim (fun p ↦ p.le.trans (Nat.zero_le _)) Eq.le
  exact and_congr_right fun _ ↦
    ⟨fun t g h ↦ t ⟨g,(Ordinary.kernel d hm B e hr g).mpr h⟩,
      fun t g ↦ t _ ((Ordinary.kernel d hm B e hr g.val).mp g.property)⟩

theorem genuine_character (hm : S.sig.kind = .M) {F : Frame S.space (nb xs .M)}
    (B : GenuineCartan.Basis F) {e : Fin (nb xs .M) ≃ Slots (bad xs .M)}
    (u : (full S).Lift F e (character S d)) (h : DualOrbit xs (root .M))
    (a : Bad.PAP (badDiagram h) .M) (χ : minimal (full S) F e →* ℂ) :
    χ = FineRefine.genuineSplit h a u ↔
      χ.comp (GenuineCartan.refined d hm B u) = GenuineCartan.inducing d hm B u h a ∧
      ∀ g : minimal (full S) F e, IsNilpotent (((full S).act g.val).val.toLinearMap - 1) →
        (Cover.root u g : ℂ) = 1 → χ g = 1 := by
  rw [(Cover.cartan d hm B u).determine _ _ _ (Cover.inflation d hm B u h a)]
  refine and_congr_right fun _ ↦ ⟨fun t g h z ↦ t ⟨g,(Cover.unit d hm B u g).mpr ⟨h,z⟩⟩,?_⟩
  intro t g
  obtain ⟨h,z⟩ := (Cover.unit d hm B u g.val).mp g.property
  exact t _ h z

end BMSZ.Theory.PrincipalFlag
