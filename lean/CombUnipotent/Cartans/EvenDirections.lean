import CombUnipotent.Cartans.EvenOdd

/-! # Number of orbits under the actual determinant-one cross group -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Roots Orbit
variable {T A B G I J U V : Type} {s r p q : ℕ}

namespace Packet
open CartanB.Frame (transport)
variable [Fintype B] [Fintype G] [Fintype U] [Fintype V]

theorem reverse_iff {e : B ⊕ G ≃ Space T A (s+r)} {f : U ⊕ V ≃ Space I J (s+r)}
    (p : T ≃ I) (q : A ≃ J) (b : B ≃ U) (c : G ≃ V)
    (v : Packet s r e) (z : Packet s r f)
    (h : ∃ y : Normal I J s r, y • v.data.reindex p.symm q.symm = z.data) :
    Reverses v.Stab ↔ Reverses z.Stab := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨u,hu⟩ := match_exists p q b c v z a ha
  let ρ := transport b c
  let D := ρ.toEquiv.trans (MulAut.conj u).toEquiv
  let N := fun g ↦ a * moveReal p q g * a⁻¹
  have he (w : Cross B G) (g : Normal T A s r) : v.Returns w g ↔ z.Returns (D w) (N g) :=
    match_square p q b c v z a ha u hu w g
  have hon : Function.Surjective N :=
    (MulAut.conj a).surjective.comp (moveReal_surjective p q)
  let small : v.Stab ≃ z.Stab := Equiv.subtypeEquiv D fun w ↦ by
    rw [returns_iff,returns_iff]
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨N g,(he w g).mp hg⟩
    · rintro ⟨y,hy⟩
      obtain ⟨g,rfl⟩ := hon y
      exact ⟨g,(he w g).mpr hy⟩
  have hd (x : v.Stab) : det (small x).val = det x.val := by
    change parity (blocks (u * transport b c x.val * u⁻¹)) = parity (blocks x.val)
    rw [map_mul blocks,map_mul blocks,map_inv blocks,map_mul,map_mul,Wreath.parity_inv,
      mul_comm (parity (blocks u)),mul_assoc,parity_sq,mul_one,blocks_parity,blocks_parity]
    change parity (rename b x.val.1) * parity (rename c x.val.2) = _
    rw [parity_rename,parity_rename]
  unfold Reverses
  rw [← small.exists_congr_right]
  simp only [hd]

theorem reverses [Fintype T] [Fintype A] {e : B ⊕ G ≃ Space T A (s+r)}
    (v : Packet s r e) : Reverses v.Stab ↔ 0 < s+r+v.data.c+v.data.d := by
  let z := v.raw.entry
  let b : B ≃ CBad z.u z.l := Fintype.equivOfCardEq ((bad_rank z.u z.l).trans z.bad).symm
  let c : G ≃ DGood z.t s r z.c z.d := Fintype.equivOfCardEq
    ((good_rank z.t s r z.c z.d).trans z.good).symm
  let p : T ≃ Fin z.t ⊕ Fin z.u := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    exact v.data.complex_count.symm)
  let q : A ≃ (Fin z.c ⊕ Fin z.d) ⊕ Fin z.l := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin]
    exact v.data.split_count.symm)
  refine (reverse_iff p q b c v (standardD z.t z.u z.c z.d z.l s r) ?_).trans (standard_odd ..)
  obtain ⟨ht,hc,hd⟩ := Assignment.base_counts (Fin z.t) (Fin z.u) (Fin z.c) (Fin z.d) (Fin z.l)
  simp only [Fintype.card_fin] at ht hc hd
  exact Assignment.match_counts _ _ v.data _ p q ht.symm hc.symm hd.symm

theorem directions [Fintype T] [Fintype A] {e : B ⊕ G ≃ Space T A (s+r)}
    (v : Packet s r e) :
    Nat.card (DirectionsOf v.Stab) =
      if Fintype.card B + Fintype.card G = 0 ∨ 0 < s+r+v.data.c+v.data.d then 1 else 2 := by
  split
  · next h =>
    exact single v.Stab (h.imp_right v.reverses.mpr)
  · next h =>
    refine two v.Stab (Nat.pos_of_ne_zero (fun h₀ ↦ h (Or.inl h₀))) ?_
    intro k
    exact (det_cases k.val).resolve_right fun hk ↦ h (Or.inr (v.reverses.mp ⟨k,hk⟩))

end Packet

variable {H : Type} [Group H] {xs : DualPart}

theorem table_size (D : H ≃* integralPair xs .D) (e : OrdersD xs p q) (z : All e) :
    Nat.card (Restriction.Piece (enlarged D e) (crossD xs) z) =
      if rankB xs .D + rankG xs .D = 0 ∨
        0 < (read z).s+(read z).r+(read z).c+(read z).d then 1 else 2 := by
  rw [← rep_entry z]
  exact (rep z).directions

end BMSZ.Counting.CartanD
