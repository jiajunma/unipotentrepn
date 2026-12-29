import CombUnipotent.Howe.SmoothOrigin
import CombUnipotent.Howe.SmoothFinite
import CombUnipotent.Analysis.NativeRallisFull
import CombUnipotent.Analysis.NativeTwistDual

/-!
# Initial representations in the smooth tower

A continuous unitary character gives a simple unitarizable smooth
object, including on the metaplectic cover at rank zero. We transfer
the deck action by an explicit topological intertwining isomorphism.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots

open UnitaryLift
variable {S : ClassicalGroup} (d : S.CoverData) (χ : UnitaryCharacter S.G)

theorem line_cw : CasselmanWallach d (operators (GLUnitary.line χ.val)) :=
  (scalar_cw d).twist χ

theorem line_simple : (GLUnitary.line χ.val).Simple :=
  ⟨inferInstanceAs (Nontrivial ℂ),fun W _ _ ↦
    IsSimpleOrder.eq_bot_or_eq_top (α := Submodule ℂ ℂ) W⟩

theorem line_unitary : Unitarizable (GLUnitary.line χ.val) :=
  GLUnitary.line_unitary (fun g ↦ by rw [Complex.normSq_eq_norm_sq,χ.unit,one_pow])

theorem genuine_match {X Y : Action S.G} (m : Action.Match X Y)
    (h : Genuine S.native.defining (operators X)) :
    Genuine S.native.defining (operators Y) := by
  intro hm g hg hn y
  obtain ⟨x,rfl⟩ := m.onto y
  change Y.act g (m.f x) = _
  rw [← m.intertwines,show X.act g x = -x from h hm g hg hn x,map_neg]

theorem line_genuine (h : InitialCharacter (S := S) χ) :
    Genuine S.native.defining (operators (GLUnitary.line χ.val)) := by
  intro hm g hg hn x
  change χ.val g • x = -x
  rw [h.genuine hm g hg hn,neg_one_smul]

variable (P : Choices) (p : Paint [])

def seed := tag p.kind p.sign (label (GLUnitary.line (first p).val))

theorem seed_simple : (tower P).Irr p.kind p.sign (seed p) :=
  (irr_iff P (line_cw (cover p.kind p.sign) (first p))).mpr (line_simple (first p))

theorem seed_unitary : Unitarizable ((tower P).rep p.kind p.sign (seed p)) :=
  TypeAPacket.matched_unitary
    (TypeAPacket.inverse (chosen P (line_cw (cover p.kind p.sign) (first p))))
    (seed_simple P p).2 (line_unitary (first p))

theorem seed_genuine :
    Genuine (groupAt p.kind p.sign).native.defining
      (operators ((tower P).rep p.kind p.sign (seed p))) :=
  genuine_match (chosen P (line_cw (cover p.kind p.sign) (first p)))
    (line_genuine _ (origin_correct _ _))

end BMSZ.Howe.SmoothTower
