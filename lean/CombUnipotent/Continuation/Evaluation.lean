import CombUnipotent.Continuation.Coinvariants

/-! # Evaluation on the basal basis in Counting Proposition 5.1 -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable {B U W : Type} [AddCommGroup W] [Module ℂ W]

/-- Translation to the wall. The nonzero images of the basal elements
give the irreducible basis without repetition. This last condition is
kept explicit since irreducibility of each image alone would not suffice. -/
structure Evaluation (ρ : Representation ℂ H V) (B U W : Type)
    [AddCommGroup W] [Module ℂ W] where
  ev : V →ₗ[ℂ] W
  basal : Basis B ℂ V
  irr : Basis U ℂ W
  lift : U → B
  hit (u : U) : ev (basal (lift u)) = irr u
  survives (b : B) : ev (basal b) ≠ 0 → ∃ u, lift u = b
  wall (b : B) : ev (basal b) = 0 → ∃ s, ρ s (basal b) = -basal b
  fixed (g : H) : ev ∘ₗ ρ g = ev

namespace Evaluation
variable {ρ : Representation ℂ H V} (D : Evaluation ρ B U W)

def back : W →ₗ[ℂ] V := D.irr.constr ℂ (D.basal ∘ D.lift)

theorem back_irr (u : U) : D.back (D.irr u) = D.basal (D.lift u) := by
  simp [back]

theorem ev_back : D.ev ∘ₗ D.back = LinearMap.id := by
  apply D.irr.ext
  intro u
  rw [LinearMap.comp_apply,D.back_irr,D.hit,LinearMap.id_apply]

theorem onto : Function.Surjective D.ev :=
  fun y ↦ ⟨D.back y, LinearMap.congr_fun D.ev_back y⟩

theorem killed (b : B) (h : D.ev (D.basal b) = 0) :
    Coinvariants.mk ρ (D.basal b) = 0 := by
  obtain ⟨s,hs⟩ := D.wall b h
  have he := Coinvariants.mk_self_apply ρ s (D.basal b)
  rw [hs,map_neg] at he
  have h₂ : (2 : ℂ) • Coinvariants.mk ρ (D.basal b) = 0 := by
    rw [two_smul,← neg_eq_iff_add_eq_zero]
    exact he
  exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)

theorem mk_back_ev :
    (Coinvariants.mk ρ ∘ₗ D.back) ∘ₗ D.ev = Coinvariants.mk ρ := by
  apply D.basal.ext
  intro b
  simp only [LinearMap.comp_apply]
  by_cases h : D.ev (D.basal b) = 0
  · rw [h,map_zero,map_zero,D.killed b h]
  obtain ⟨u,rfl⟩ := D.survives b h
  rw [D.hit,D.back_irr]

theorem kernel : LinearMap.ker D.ev = Coinvariants.ker ρ := by
  ext v
  rw [LinearMap.mem_ker, ← Coinvariants.mk_eq_zero]
  constructor
  · intro he
    rw [← D.mk_back_ev, LinearMap.comp_apply, he, map_zero]
  · intro he
    rw [← Coinvariants.lift_mk ρ D.ev D.fixed v, he, map_zero]

def descend : ρ.Coinvariants ≃ₗ[ℂ] W :=
  (Submodule.quotEquivOfEq _ _ D.kernel.symm).trans (D.ev.quotKerEquivOfSurjective D.onto)

theorem descend_mk (v : V) : D.descend (Coinvariants.mk ρ v) = D.ev v := rfl

end Evaluation

theorem prop_5_1 [Finite H] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (φ : H →* G) (D : Evaluation (ρ.comp φ) B U W) :
    Nat.card U = inducedMultiplicity φ 1 ρ :=
  (finrank_eq_nat_card_basis D.irr).symm.trans
    (D.descend.finrank_eq.symm.trans (coinv_rank ρ φ))

end BMSZ.Counting.Continuation
