import CombUnipotent.Theory.TensorComparison

/-! # Twisting the action of a class representative by a character -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

variable {G : Type} [Group G] {X Y : Action G}

/-- Realization of a twist on a second representative. -/
structure CharacterIso (X Y : Action G) (χ : G →* ℂ) where
  e : X.V ≃L[ℂ] Y.V
  comm : ∀ g v, e (χ g • X.act g v) = Y.act g (e v)

namespace CharacterIso
variable {χ : G →* ℂ} (d : CharacterIso X Y χ)

theorem back (g : G) (v : Y.V) :
    d.e.symm (Y.act g v) = χ g • X.act g (d.e.symm v) := by
  apply d.e.injective
  rw [d.e.apply_symm_apply,d.comm,d.e.apply_symm_apply]

def opposite (χ : G →* ℂ) : G →* ℂ where
  toFun g := χ g⁻¹
  map_one' := by simp
  map_mul' x y := by rw [mul_inv_rev,map_mul,mul_comm]

def symm : CharacterIso Y X (opposite χ) where
  e := d.e.symm
  comm g v := by
    rw [map_smul,d.back,← mul_smul]
    have hh : opposite χ g * χ g = 1 := by
      change χ g⁻¹ * χ g = _
      rw [← map_mul,inv_mul_cancel,map_one]
    rw [hh,one_smul]

include d in
theorem simple (h : X.Simple) : Y.Simple := by
  have := h.1
  refine ⟨d.e.injective.nontrivial,?_⟩
  intro W hc hw
  let P := W.comap d.e.toLinearEquiv.toLinearMap
  have hp : IsClosed (P : Set X.V) := hc.preimage d.e.continuous
  have ha (g : G) (x : X.V) (hx : x ∈ P) : X.act g x ∈ P := by
    have hu := W.smul_mem (χ g⁻¹) (hw g (d.e x) hx)
    rw [← d.comm,map_smul,← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul] at hu
    exact hu
  rcases h.2 P hp ha with hp'|hp'
  · left
    apply (Submodule.eq_bot_iff W).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := d.e.surjective y
    rw [(Submodule.eq_bot_iff P).mp hp' x hy,map_zero]
  · right
    apply Submodule.eq_top_iff'.mpr
    intro y
    obtain ⟨x,rfl⟩ := d.e.surjective y
    exact Submodule.eq_top_iff'.mp hp' x

include d in
theorem simple_iff : X.Simple ↔ Y.Simple := ⟨d.simple,d.symm.simple⟩

end CharacterIso

/-- Twisting permutes the isomorphism classes in the smooth category.
The representatives need not be definitionally equal to their tensor products. -/
structure CharacterOp (T : Tower) (s : Kind) (z : Signs) where
  χ : T.G s z →* ℂ
  perm : T.A ≃ T.A
  cw : ∀ a, a ∈ T.cw s z ↔ perm a ∈ T.cw s z
  model : ∀ a ∈ T.cw s z, CharacterIso (T.rep s z a) (T.rep s z (perm a)) χ

namespace CharacterOp
variable {T : Tower} {s : Kind} {z : Signs} (d : CharacterOp T s z) {a : T.A}

theorem irr : T.Irr s z (d.perm a) ↔ T.Irr s z a := by
  rw [Tower.Irr,Tower.Irr,← d.cw]
  exact and_congr_right (fun h ↦ (d.model _ h).simple_iff.symm)

theorem back (h : T.Irr s z a) : T.Irr s z (d.perm.symm a) :=
  d.irr.mp (by rw [Equiv.apply_symm_apply];exact h)

end CharacterOp

end BMSZ.Theory
