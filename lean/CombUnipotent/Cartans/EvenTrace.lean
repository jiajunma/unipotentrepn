import CombUnipotent.Cartans.EvenRows

/-! # The full signed induction at any type D frame -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Symbols Orbit Continuation
variable {T A B G U V : Type} {t u c d l s r p q : ℕ}
  {xs : DualPart} {axial : Bool}

theorem compare [Fintype T] [Fintype A] [Fintype B] [Fintype G] [Fintype U] [Fintype V]
    {e : B ⊕ G ≃ Space T A (s+r)} {f : U ⊕ V ≃ LayoutAxes t u c d l (s+r)}
    (v : Packet s r e) (z : Packet s r f) {L : Line (Cross U V)} (D : Standard axial z L)
    (a : B ≃ U) (b : G ≃ V)
    (ht : v.data.t₁ = t) (hu : v.data.t₂ = u) (hc : v.data.c = c)
    (hd : v.data.d = d) (hl : v.data.a' = l) (w : Cross B G) :
    (v.orbitLine axial).induced.character w = L.induced.character (Frame.transport a b w) := by
  have hp : Fintype.card T = Fintype.card (Fin t ⊕ Fin u) := by
    rw [← v.data.complex_count,ht,hu,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have hq : Fintype.card A = Fintype.card ((Fin c ⊕ Fin d) ⊕ Fin l) := by
    rw [← v.data.split_count,hc,hd,hl]
    simp
  let p := Fintype.equivOfCardEq hp
  let q := Fintype.equivOfCardEq hq
  rw [← D.character]
  apply Packet.orbit_character p q a b v z axial _ w
  rw [D.data]
  obtain ⟨h₁,h₂,h₃⟩ := Assignment.base_counts (Fin t) (Fin u) (Fin c) (Fin d) (Fin l)
  simp only [Fintype.card_fin] at h₁ h₂ h₃
  exact Assignment.match_counts _ _ v.data _ p q
    (ht.trans h₁.symm) (hc.trans h₂.symm) (hd.trans h₃.symm)

theorem frame_D (h : DualOrbit xs (root .D)) (i : Branch)
    (x : Shape p q) {e : AxisB xs .D ⊕ AxisG xs .D ≃ x.axes}
    (v : Packet x.s x.r e) (w : integralPair xs .D) :
    (v.orbitLine false).induced.character (restrict xs .D w) =
      sources h i (p-rankB xs .D,q-rankB xs .D) (row (v.entry x)) w := by
  let z := v.entry x
  let a : AxisB xs .D ≃ CBad z.u z.l := Fintype.equivOfCardEq
    ((bad_rank z.u z.l).trans z.bad).symm
  let b : AxisG xs .D ≃ DGood z.t z.s z.r z.c z.d := Fintype.equivOfCardEq
    ((good_rank z.t z.s z.r z.c z.d).trans z.good).symm
  refine (compare v _ (orderedD z.t z.u z.c z.d z.l x.s x.r) a b rfl rfl rfl rfl rfl _).trans ?_
  erw [lineD,Line.prod_char]
  change (outer _ _).character (rename a w.1.val,rename b w.2.val) =
    sourceTrace (Bpart xs .D) (BadD z.u z.l) w.1 *
    sourceTrace (Gpart xs .D) (GoodD z.t z.s z.r z.c z.d) w.2
  erw [char_outer,sourceTrace_eq (S := BadD z.u z.l) a,
    sourceTrace_eq (S := GoodD z.t z.s z.r z.c z.d) b]
  rfl

theorem inactive_D (h : DualOrbit xs (root .D)) (i : Branch)
    (k : SourceIndex .D (p,q)) (hb : (badSource .D k.1).rank ≠ rankB xs .D)
    (g : integralPair xs .D) : sources h i (p,q) k g = 0 := by
  change sourceTrace (Bpart xs .D) (badSource .D k.1) g.1 *
    sourceTrace (Gpart xs .D) (datum .D k.2.val) g.2 = 0
  have he : (Bpart xs .D).S.rank ≠ (badSource .D k.1).rank := Ne.symm hb
  rw [sourceTrace,dite_eq_right he]
  exact zero_mul _

end BMSZ.Counting.CartanD
