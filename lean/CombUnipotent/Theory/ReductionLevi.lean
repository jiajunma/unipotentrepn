import CombUnipotent.Theory.ReductionSeries
import CombUnipotent.Theory.GeneralLinearUnitary
import CombUnipotent.Theory.InducedUnitaryNormalized

/-! # Pull back the normalized model and apply the genuine linear factor precisely in type M -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open InducedUnitary
open GLUnitary (Family covered)
open UnitaryLift (Unitarizable)

namespace InducedUnitary
variable {G H J : Type} [_root_.Group G] [_root_.Group H] [_root_.Group J]
  {X : Action G} {Y : Action H} {Z Z' : Action J}

/-- Keep the same compact space, change of variables and square root
of the Jacobian when passing to an equivalent representative. -/
def Model.pull (m : Model X Y Z) (f : Action.Match Z' Z) : Model X Y Z' where
  K := m.K
  dk := m.dk
  picture := {
    eval := fun k ↦ (m.picture.eval k).comp f.f.toLinearMap
    joint := m.picture.joint.comp ((f.f.continuous.comp continuous_fst).prodMk continuous_snd)
    separates := fun x hx ↦ f.top.injective ((m.picture.separates (f.f x) hx).trans
      (map_zero f.f).symm)
    κ := m.picture.κ
    levi := m.picture.levi
    j := m.picture.j
    translate := by
      intro g x k
      change m.picture.eval k (f.f (Z'.act g x)) = _
      rw [f.intertwines,m.picture.translate]
      rfl
    jac := m.picture.jac }
  point := m.point
  dense := by
    change DenseRange (fun x ↦ m.picture.eval m.point (f.f x))
    intro v
    have h : Set.range (fun x ↦ m.picture.eval m.point (f.f x)) =
        Set.range (m.picture.eval m.point) := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨f.f x,rfl⟩
      · rintro ⟨x,rfl⟩
        obtain ⟨z,rfl⟩ := f.onto x
        exact ⟨z,rfl⟩
    rw [h]
    exact m.dense v

theorem Normalized.pull (m : Normalized X Y Z) (f : Action.Match Z' Z) :
    Normalized X Y Z' := by
  obtain ⟨m⟩ := m
  exact ⟨m.pull f⟩

end InducedUnitary

variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {L : A.Linear}
  {H G : Type} [_root_.Group H] [_root_.Group G] {Y : Action H} {Z Z' : Action G}

/-- The metaplectic row uses (2.6) on the bad factors. All other
rows use the real or quaternionic factors without that twist. -/
def FromLevi (s : Kind) (F : Family L) (x : L.model.U) (Y : Action H) (Z : Action G) : Prop :=
  if s = .M then ∃ hr : L.quaternionic = false, Normalized (covered hr (F.rep x)) Y Z
  else Normalized (F.rep x) Y Z

namespace FromLevi
variable {F : Family L} {x : L.model.U}

omit hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels in
theorem pull (b : FromLevi s F x Y Z) (f : Action.Match Z' Z) : FromLevi s F x Y Z' := by
  unfold FromLevi at *
  split at b <;> rename_i ht
  · obtain ⟨hr,hq⟩ := b
    rw [ite_eq_left ht]
    exact ⟨hr,hq.pull f⟩
  · rw [ite_eq_right ht]
    exact b.pull f

theorem unitary (b : FromLevi s F x Y Z) (m : BadModel D h L)
    (hF : F ∈ D.linearFamilies L) (hy : Unitarizable Y) (hs : Z.Simple) :
    Unitarizable Z := by
  unfold FromLevi at b
  split at b
  · obtain ⟨hr,hq⟩ := b
    exact hq.unitarizable (F.covered_unitary m.member hF hr x).1 hy hs
  · exact b.unitarizable (F.unitary m.member hF x) hy hs

end FromLevi

end BMSZ.Theory
