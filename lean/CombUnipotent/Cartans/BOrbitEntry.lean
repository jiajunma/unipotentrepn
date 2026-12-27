import CombUnipotent.Cartans.BTrace
import CombUnipotent.Cartans.BStandard

/-! # The row selected by an arbitrary signed frame -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Cartans Orbit Symbols

private theorem cast_index {b t a t' a' : ℕ} (ht : t = t') (ha : a = a')
    (z : Index b t a) :
    (Equiv.cast (show Index b t a = Index b t' a' by rw [ht,ha]) z).val = z.val := by
  subst t' a'
  rfl

private theorem converted {B G T A S R : Type}
    [Fintype T] [Fintype A] [Fintype S] [Fintype R] [Fintype B] [Fintype G]
    {e : B ⊕ G ≃ Axes T A S R} {b : ℕ} (hb : Fintype.card B = b) (v : Frame e) :
    (Choice.orbits S R (Equiv.cast (show
      MulAction.orbitRel.Quotient (RealWeyl T A S R) (Choice T A (Fintype.card B)) =
      MulAction.orbitRel.Quotient (RealWeyl T A S R) (Choice T A b) by rw [hb])
      (Frame.reduction e (Quotient.mk _ v.point)))).val = (v.data.c,v.data.d) := by
  subst b
  rfl

variable {xs : DualPart} {p q : ℕ} (h : DualOrbit xs (root .B))
  (e : ∀ x : Cartan p q, Coordinates xs ≃ x.axes)
  (x : Cartan p q) (v : Frame (e x))

def orbitOf (e : ∀ x : Cartan p q, Coordinates xs ≃ x.axes)
    (x : Cartan p q) (v : Frame (e x)) : AllOrbits e :=
  ⟨x,Quotient.mk _ v.point⟩

theorem parameterOf :
    let z := allParameters h e (orbitOf e x v)
    z.toCartan = x ∧ z.c = v.data.c ∧ z.d = v.data.d := by
  let b := nb xs .B
  have hb : Fintype.card (Bpart xs .B).I = b := rank_bad_part h
  have he := converted hb v
  have ht := Fintype.card_fin x.t
  have ha := Fintype.card_fin x.a
  let y := (Frame.reduction (e x)) (Quotient.mk _ v.point)
  let z : x.Orbits b := Equiv.cast (by rw [← hb]) y
  let w := Choice.orbits (Fin (compact p q x).s) (Fin (compact p q x).r) z
  have hw := (cast_index ht ha w).trans he
  exact ⟨rfl,congrArg Prod.fst hw,congrArg Prod.snd hw⟩

include h in
theorem count_bad : v.data.badCount = nb xs .B :=
  v.choice.property.trans (rank_bad_part h)

theorem entry_sizes (hz : Form xs .B (p,q)) (hf : Fits xs .B (p,q)) (i : Branch) :
    let k := crossList h hz hf i e (orbitOf e x v)
    v.data.t₁ = k.badSizes.1 ∧ v.data.t₂ = k.goodSizes.1 ∧
    v.data.c = k.badSizes.2.2.1 ∧ v.data.d = k.badSizes.2.2.2 ∧ v.data.a' = k.goodSizes.2.2 ∧
    (compact p q x).s = k.goodSizes.2.1.1 ∧ (compact p q x).r = k.goodSizes.2.1.2 := by
  let z := allParameters h e (orbitOf e x v)
  let k := crossList h hz hf i e (orbitOf e x v)
  have hk : liveIndices h i (residual_rank h hz hf) k =
      CartanB.factors (p := p) (q := q) hf.1 hf.2 z :=
    Equiv.apply_symm_apply _ _
  let a := badPart z
  let u := compact (p - nb xs .B) (q - nb xs .B) (goodPart z)
  have ha : k.badSizes.1 = a.t := congrArg (fun y ↦ y.1.t) hk
  have hb : k.badSizes.2.2.1 = z.c := congrArg (fun y ↦ y.1.c) hk
  have hc : k.badSizes.2.2.2 = z.d := congrArg (fun y ↦ y.1.d) hk
  have ht : k.goodSizes.1 = u.t := congrArg (fun y ↦ y.2.t) hk
  have hd : k.goodSizes.2.2 = u.a := congrArg (fun y ↦ y.2.a) hk
  have hs : k.goodSizes.2.1.1 = u.s := congrArg (fun y ↦ y.2.s) hk
  have hr : k.goodSizes.2.1.2 = u.r := congrArg (fun y ↦ y.2.r) hk
  change _ = k.badSizes.1 ∧ _ = k.goodSizes.1 ∧ _ = k.badSizes.2.2.1 ∧
    _ = k.badSizes.2.2.2 ∧ _ = k.goodSizes.2.2 ∧ _ = k.goodSizes.2.1.1 ∧ _ = k.goodSizes.2.1.2
  rw [ha,hb,hc,ht,hd,hs,hr]
  have hx : z.toCartan = x ∧ z.c = v.data.c ∧ z.d = v.data.d := parameterOf h e x v
  have hn := count_bad h e x v
  unfold Assignment.badCount at hn
  have h₁ := v.data.complex_count
  have h₂ := v.data.split_count
  rw [Fintype.card_fin] at h₁ h₂
  have hxt : z.t = x.t := congrArg Cartan.t hx.1
  have hxa : z.a = x.a := congrArg Cartan.a hx.1
  let t₁ := (nb xs .B - (z.c + z.d))/2
  let t₂ := z.t - t₁
  let l := z.a - (z.c + z.d)
  change v.data.t₁ = t₁ ∧ v.data.t₂ = t₂ ∧ v.data.c = z.c ∧ v.data.d = z.d ∧ v.data.a' = l ∧
    (q - (2*x.t+x.a))/2 = (q - nb xs .B - (2*t₂+l))/2 ∧
    (p - (2*x.t+x.a))/2 = (p - nb xs .B - (2*t₂+l))/2
  unfold l t₂ t₁
  omega

end BMSZ.Counting.CartanB
