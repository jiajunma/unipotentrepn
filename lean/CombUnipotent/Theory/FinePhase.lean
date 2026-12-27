import CombUnipotent.Theory.FinePhaseLift

/-! # The finite phase test at the actual bad factor in the metaplectic row -/

noncomputable section

namespace BMSZ.Theory.FinePhase
open Matrix Submodule
open scoped Classical InnerProductSpace RealInnerProductSpace

open BMSZ.Orbit
open GLPrincipal (Factors)
open GLUnitary (Piece)
variable {b : DualPart}
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open GLUnitary (standard project)
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ}
open Analysis.SectionTen.InductionStep
open ClassicalGroup.NativeMiddle
open FineMatrix.Native
variable (S : ClassicalGroup) (d : S.CoverData) (hm : S.sig.kind = .M)
    (F : Frame S.space n) (e : Fin n ≃ Slots b)
open FineSections (toParabolic)
variable (ζ : (full S).parabolic F e →* ℂ)

include hm in
theorem of_lift (pos : ∀ j : Fin b.length, 0 < b.get j)
    (u : (full S).Lift F e (character S d))
    (hu : (GLUnitary.chi _).comp u.map = ζ) : Checks S d F e ζ := by
  subst ζ
  refine ⟨GLUnitary.chi_continuous.comp u.cont,?_,?_,?_⟩
  · intro q
    rw [MonoidHom.comp_apply,GLUnitary.chi_square,u.over]
  · obtain ⟨z,hz,hc⟩ := deck_lift S d hm F e
    exact ⟨z,hz,hc,(u.phase z).trans hc⟩
  · intro i
    let v := EuclideanSpace.basisFun (Piece b i) ℝ ⟨0,pos i⟩
    obtain ⟨k,hk⟩ := reflection (full S) F e i (ℝ ∙ v)ᗮ.reflection
    exact ⟨v,(EuclideanSpace.basisFun (Piece b i) ℝ).norm_eq_one _,k,hk,u.phase k⟩

open FinePure (Setup order)
open Counting Counting.BlockSigns
variable {xs : DualPart} {T : Tower} {C : Charts T} {A : Stage}
    (v : Position C A .M (Langlands.BadGroup.sign xs .M))
    (D : A.toClassicalGroup.CoverData)
    (α : (full A.toClassicalGroup).parabolic (Setup.positiveFrame v) (order xs .M) →* ℂ)

theorem spans : Spans (Setup.positiveFrame v) := by
  unfold Setup.positiveFrame FineMatrix.Native.symplectic
  apply classified
  exact symplectic _

theorem lift_iff (h : DualOrbit xs (root .M)) :
    Checks A.toClassicalGroup D (Setup.positiveFrame v) (order xs .M) α ↔
    ∃ u : (full A.toClassicalGroup).Lift (Setup.positiveFrame v) (order xs .M)
      (character A.toClassicalGroup D), (GLUnitary.chi _).comp u.map = α := by
  constructor
  · intro t
    exact ⟨t.lift v.kind (spans v) (half _ D v.kind
      (Setup.signature (s := .M) v).1 (Setup.signature (s := .M) v).2),rfl⟩
  rintro ⟨u,hu⟩
  exact of_lift _ _ v.kind _ _ _ (fun j ↦ (h.gl _ (List.get_mem _ j)).1) u hu

/-- Use the same scalar character as the actual GL induction stages. -/
def setup (t : Checks A.toClassicalGroup D (Setup.positiveFrame v) (order xs .M) α)
    (B : CharacterSpace A.G)
    (reg : ∀ X ∈ B.cw, FineExterior.Regular (full A.toClassicalGroup).compact.subtype X) :
    Setup B xs .M :=
  Setup.cover v D (t.lift v.kind (spans v) (half _ D v.kind
    (Setup.signature (s := .M) v).1 (Setup.signature (s := .M) v).2)) B reg

theorem setup_phase (t : Checks A.toClassicalGroup D (Setup.positiveFrame v) (order xs .M) α)
    (B : CharacterSpace A.G)
    (reg : ∀ X ∈ B.cw, FineExterior.Regular (full A.toClassicalGroup).compact.subtype X) :
    (setup v D α t B reg).twist.phase = α := rfl

end BMSZ.Theory.FinePhase
