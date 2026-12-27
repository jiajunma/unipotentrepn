import CombUnipotent.Theory.PrincipalFlagCharacter

/-! # The full refined parabolic maps to the diagonal pullback of the cover -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n r : ℕ} {b : DualPart}
variable {D : Model C G} {F : Frame C n} {e : Fin n ≃ Slots b}
open GenuineCartan (group orientation phase torus)
namespace Cover
variable [TopologicalSpace G] {χ : D.compact →* ℂ} (u : D.Lift F e χ)

def root : minimal D F e →* ℂˣ :=
  (MonoidHom.snd _ _).comp ((GLUnitary.cover _).subtype.comp (u.map.comp (inclusion D F e)))

theorem square (g : minimal D F e) : (root u g : ℂ)^2 = orientation n (diagonal D F e g) := by
  change GLUnitary.chi _ (u.map (inclusion D F e g)) ^ 2 = _
  rw [GLUnitary.chi_square,u.over,sign_det]

def project : minimal D F e →* group n :=
  ((diagonal D F e).prod (root u)).codRestrict _ fun g ↦
    (GenuineCartan.mem _ _).mpr (square u g)

theorem projects (g : minimal D F e) : torus n (project u g) = diagonal D F e g := rfl

theorem projects_phase (g : minimal D F e) :
    phase n (project u g) = GLUnitary.chi _ (u.map (inclusion D F e g)) := rfl

theorem continuous [IsTopologicalGroup G] (hc : D.Coefficients) : Continuous (project u) := by
  apply continuous_induced_rng.mpr
  have hi : Continuous (inclusion D F e) := continuous_subtypeVal.subtype_mk _
  have hz : Continuous (root u) :=
    continuous_snd.comp (continuous_subtypeVal.comp (u.cont.comp hi))
  exact (continuous_diagonal hc F e).prodMk hz

theorem kernel (g : minimal D F e) :
    project u g = 1 ↔ diagonal D F e g = 1 ∧ (root u g : ℂ) = 1 := by
  constructor
  · intro hg
    exact ⟨(congrArg (torus n) hg).trans (map_one _),(congrArg (phase n) hg).trans (map_one _)⟩
  rintro ⟨ht,hz⟩
  exact GenuineCartan.ext (ht.trans (map_one _).symm) (hz.trans (map_one _).symm)

end Cover

end BMSZ.Theory.PrincipalFlag
