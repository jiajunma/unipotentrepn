import CombUnipotent.Theory.GoodUnitaryFairBlocks
import CombUnipotent.Theory.InducedUnitaryHilbert

/-! # Nonzero continuous intertwining maps and genuine twists -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open InducedUnitary UnitaryLift Covariant.Signature

variable {H : Type} [Group H] {X Y : Action H}

/-- A realization only has to provide a nonzero map. -/
def Occurs (X Y : Action H) : Prop :=
  ∃ f : X.V →L[ℂ] Y.V, X.Intertwines Y f ∧ f ≠ 0

theorem injective (hs : X.Simple) {f : X.V →L[ℂ] Y.V}
    (hi : X.Intertwines Y f) (hn : f ≠ 0) : Function.Injective f := by
  have h (g : H) (v : X.V) (hv : v ∈ f.ker) : X.act g v ∈ f.ker := by
    change f v = 0 at hv
    change f (X.act g v) = 0
    rw [hi,hv,map_zero]
  rcases hs.2 f.ker f.isClosed_ker h with hk|hk
  · exact LinearMap.ker_eq_bot.mp hk
  · exact (hn (ContinuousLinearMap.ext fun v ↦ Submodule.eq_top_iff'.mp hk v)).elim

theorem Occurs.unitarizable (h : Occurs X Y) (hs : X.Simple) (hu : Unitarizable Y) :
    Unitarizable X := by
  obtain ⟨f,hi,hn⟩ := h
  obtain ⟨U,he⟩ := hilbert_iff.mp hu
  let W : HilbertMap X := {
    E := U.E
    embed := U.embed.comp f
    invariant := by
      intro g v w
      simp only [ContinuousLinearMap.comp_apply]
      rw [hi _ _,hi _ _,U.invariant] }
  exact W.unitarizable (he.comp (injective hs hi hn))

variable {g : GroupLabel} {e : H ≃* group g} {A : Action (group (Opposition.plain g))}

/-- The global determinant phase, with ordinary phase one. -/
abbrev retwist (e : H ≃* group g) (A : Action (group (Opposition.plain g))) : Action H :=
  GLUnitary.twist (Opposition.project e) (Opposition.character e true) A

theorem retwist_unitary (e : H ≃* group g) :
    Unitarizable (retwist e A) ↔ Unitarizable A :=
  GLUnitary.twist_iff (Opposition.project_onto e) (Opposition.character_unit e true)

theorem Occurs.genuine (h : Occurs X (retwist e A)) (hs : X.Simple) :
    Opposition.Genuine e X := by
  obtain ⟨f,hi,hn⟩ := h
  intro x hx v
  apply injective hs hi hn
  erw [hi,map_smul,GLUnitary.twist_apply,hx,map_one,Opposition.character_dual]
  rfl

theorem descent_iff (hp : Opposition.Genuine e X) :
    Occurs (Opposition.down false hp) A ↔ Occurs X (retwist e A) := by
  constructor
  · rintro ⟨f,hi,hn⟩
    refine ⟨f,?_,hn⟩
    intro x v
    change f (X.act x v) = Opposition.character e true x • A.act (Opposition.project e x) (f v)
    rw [← hi,Opposition.down_apply,map_smul,smul_smul,mul_comm,Opposition.character_cancel,one_smul]
  · rintro ⟨f,hi,hn⟩
    refine ⟨f,?_,hn⟩
    intro y v
    obtain ⟨x,rfl⟩ := Opposition.project_onto e y
    erw [Opposition.down_apply,map_smul,hi,GLUnitary.twist_apply,smul_smul,
      Opposition.character_cancel,one_smul]
    rfl

end BMSZ.Theory.GoodUnitary.Fair
