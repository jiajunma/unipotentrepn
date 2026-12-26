import CombUnipotent.Continuation.Blocks

/-! # Wall coordinates on each cell of the associated variety filtration -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
variable {C U W : Type} [Fintype C] [AddCommGroup W] [Module ℂ W]
  {Q : C → FDRep ℂ G} {φ : H →* G} {ρ : Representation ℂ G V}

namespace Evaluation

variable {B : Type} {τ : Representation ℂ H V} (e : Evaluation τ B U W)

theorem lift_injective : Function.Injective e.lift := by
  intro u v h
  apply e.irr.injective
  rw [← e.hit, ← e.hit, h]

theorem ev_coord (u : U) (x : V) :
    e.irr.repr (e.ev x) u = e.basal.repr x (e.lift u) := by
  suffices e.irr.coord u ∘ₗ e.ev = e.basal.coord (e.lift u) from
    DFunLike.congr_fun this x
  apply e.basal.ext
  intro i
  by_cases h : e.ev (e.basal i) = 0
  · have hn : i ≠ e.lift u := by
      rintro rfl
      exact e.irr.ne_zero u ((e.hit u).symm.trans h)
    simp [h,Ne.symm hn]
  obtain ⟨v,rfl⟩ := e.survives _ h
  simp [e.hit,Finsupp.single_apply,e.lift_injective.eq_iff]

theorem fixed_coord (u : U) (s : H) (x : V) :
    e.basal.repr (τ s x) (e.lift u) = e.basal.repr x (e.lift u) := by
  rw [← e.ev_coord,← e.ev_coord]
  exact congrArg (fun z ↦ e.irr.repr z u) (DFunLike.congr_fun (e.fixed s) x)

end Evaluation

namespace ByCells
variable (D : ByCells ρ Q) (e : Evaluation (ρ.comp φ) (Σ c, D.I c) U W)

abbrev Survivors (c : C) := {u : U // (e.lift u).1 = c}

def row {c : C} (u : D.Survivors e c) : D.I c := u.prop ▸ (e.lift u.val).2

omit [Fintype C] in
theorem mk_row {c : C} (u : D.Survivors e c) :
    (⟨c,D.row e u⟩ : Σ c, D.I c) = e.lift u.val := by
  obtain ⟨u,rfl⟩ := u
  rfl

omit [Fintype C] in
theorem row_injective (c : C) : Function.Injective (D.row e (c := c)) := by
  intro u v h
  apply Subtype.ext
  apply e.lift_injective
  rw [← D.mk_row e u,← D.mk_row e v,h]

def localEv (c : C) : (Q c).V →ₗ[ℂ] (D.Survivors e c → ℂ) :=
  LinearMap.pi fun u ↦ (D.localBasis c).coord (D.row e u)

omit [Fintype C] in
theorem localEv_apply (c : C) (v : (Q c).V) (u : D.Survivors e c) :
    D.localEv e c v u = (D.localBasis c).repr v (D.row e u) := rfl

omit [Fintype C] in
theorem entry_eq (hb : e.basal = D.basal) (c : C) (s : H) (i j : D.I c) :
    (D.localBasis c).repr (realize (Q c) (φ s) (D.localBasis c j)) i =
      e.basal.repr (ρ (φ s) (e.basal ⟨c,j⟩)) ⟨c,i⟩ := by
  rw [hb,D.entry]

omit [Fintype C] in
theorem local_fixed (hb : e.basal = D.basal) (c : C) (s : H) :
    D.localEv e c ∘ₗ ((realize (Q c)).comp φ) s = D.localEv e c := by
  apply (D.localBasis c).ext
  intro j
  funext u
  simp only [LinearMap.comp_apply,localEv_apply,MonoidHom.comp_apply,D.entry_eq e hb,
    D.mk_row e]
  rw [show ρ (φ s) = (ρ.comp φ) s from rfl,e.fixed_coord]
  rw [← D.mk_row e u]
  simp [Finsupp.single_apply]

omit [Fintype C] in
theorem local_wall (hb : e.basal = D.basal) (c : C) (j : D.I c)
    (hz : D.localEv e c (D.localBasis c j) = 0) :
    ∃ s, ((realize (Q c)).comp φ) s (D.localBasis c j) = -D.localBasis c j := by
  have hz' : e.ev (e.basal ⟨c,j⟩) = 0 := by
    by_contra hn
    obtain ⟨u,hu⟩ := e.survives _ hn
    let v : D.Survivors e c := ⟨u,congrArg Sigma.fst hu⟩
    have hv : D.row e v = j := by
      exact sigma_mk_injective (D.mk_row e v |>.trans hu)
    have hr := congrFun hz v
    simp [localEv_apply,hv] at hr
  obtain ⟨s,hs⟩ := e.wall _ hz'
  refine ⟨s,(D.localBasis c).repr.injective ?_⟩
  ext i
  rw [MonoidHom.comp_apply,D.entry_eq e hb]
  change ρ (φ s) (e.basal ⟨c,j⟩) = _ at hs
  rw [hs]
  simp [Finsupp.single_apply]

variable [Fintype U]

def onCell (hb : e.basal = D.basal) (c : C) :
    Evaluation ((realize (Q c)).comp φ) (D.I c) (D.Survivors e c)
      (D.Survivors e c → ℂ) where
  ev := D.localEv e c
  basal := D.localBasis c
  irr := Pi.basisFun ℂ _
  lift := D.row e
  hit u := by
    funext v
    simp [localEv_apply, Finsupp.single_apply, (D.row_injective e c).eq_iff, Pi.single_apply]
  survives j hj := by
    by_contra! hn
    exact hj (funext fun u ↦ by simp [localEv_apply,hn u])
  wall := D.local_wall e hb c
  fixed := D.local_fixed e hb c

omit [Fintype C] in
theorem local_count [Finite H] [Finite G] (hb : e.basal = D.basal) (c : C) :
    Nat.card (D.Survivors e c) = inducedMultiplicity φ 1 (realize (Q c)) :=
  prop_5_1 _ φ (D.onCell e hb c)

variable {A : C → Prop}

omit [Fintype C] in
theorem hit_cell (h : ∀ c, Nat.card (D.Survivors e c) = if A c then 1 else 0) (u : U) :
    A (e.lift u).1 := by
  let c := (e.lift u).1
  have : Nonempty (D.Survivors e c) := ⟨u,rfl⟩
  have hp := Nat.card_pos (α := D.Survivors e c)
  rw [h] at hp
  exact by_contra fun hn ↦ (by rw [ite_eq_right hn] at hp; exact hp.ne rfl)

def indexEquiv (h : ∀ c, Nat.card (D.Survivors e c) = if A c then 1 else 0) :
    U ≃ {c // A c} := by
  refine Equiv.ofBijective (fun u ↦ ⟨(e.lift u).1,D.hit_cell e h u⟩) ⟨?_,?_⟩
  · intro u v he
    have hv : (e.lift v).1 = (e.lift u).1 := congrArg Subtype.val he.symm
    have h₁ := (h (e.lift u).1).trans (ite_eq_left (D.hit_cell e h u))
    have hs := (Nat.card_eq_one_iff_unique.mp h₁).1
    exact congrArg Subtype.val (hs.elim ⟨u,rfl⟩ ⟨v,hv⟩)
  · rintro ⟨c,hc⟩
    obtain ⟨u,hu⟩ := (Nat.card_eq_one_iff_unique.mp ((h c).trans (ite_eq_left hc))).2
    exact ⟨u,Subtype.ext hu⟩

end ByCells

end BMSZ.Counting.Continuation
