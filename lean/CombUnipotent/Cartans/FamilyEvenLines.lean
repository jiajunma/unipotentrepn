import CombUnipotent.Cartans.FamilyLines
import CombUnipotent.Cartans.EvenTable

/-! # Even orthogonal stabilizers and signs at arbitrary representatives -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp Cartans Orbit Symbols Continuation
open scoped Classical

variable {T A I J B G U V : Type} {t u c d l s r : ℕ} {axial : Bool}

namespace Packet

variable {e : B ⊕ G ≃ Space T A (s+r)} {f : U ⊕ V ≃ Space I J (s+r)}
  [Fintype T] [Fintype I] [Fintype B] [Fintype G] [Fintype U] [Fintype V]

theorem orbit_change (axial : Bool) (p : T ≃ I) (q : A ≃ J) (b : B ≃ U) (c : G ≃ V)
    (v : Packet s r e) (z : Packet s r f)
    (h : ∃ y : Normal I J s r, y • v.data.reindex p.symm q.symm = z.data) :
    Nonempty (InducingChange (Frame.transport b c) (v.orbitLine axial) (z.orbitLine axial)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨u,hu⟩ := match_exists p q b c v z a ha
  let N := fun g ↦ a * moveReal p q g * a⁻¹
  have hon : Function.Surjective N :=
    (MulAut.conj a).surjective.comp (moveReal_surjective p q)
  refine compare_returns (χ := (sign _ _ _ _ axial).comp v.conjugate)
    (ψ := (sign _ _ _ _ axial).comp z.conjugate) v.returns_iff z.returns_iff
    (Frame.transport b c) u N hon (match_square p q b c v z a ha u hu) ?_
  intro x y hy
  have hg : z.Returns y.val (N (v.conjugate x)) := by
    rw [hy]
    exact (match_square p q b c v z a ha u hu _ _).mp (v.returns_conjugate x)
  change sign _ _ _ _ axial (z.conjugate y) = sign _ _ _ _ axial (v.conjugate x)
  have hr : sign I J s r axial (moveReal p q (v.conjugate x)) = sign T A s r axial (v.conjugate x) :=
    move_sign p q (v.conjugate x) axial
  rw [← z.unique _ _ hg,← hr]
  unfold N
  rw [map_mul,map_mul,mul_comm (sign _ _ _ _ axial a),mul_assoc,← map_mul,mul_inv_cancel,
    map_one,mul_one]

end Packet

theorem compare_lines [Fintype T] [Fintype A] [Fintype B] [Fintype G] [Fintype U] [Fintype V]
    {e : B ⊕ G ≃ Space T A (s+r)} {f : U ⊕ V ≃ LayoutAxes t u c d l (s+r)}
    (v : Packet s r e) (z : Packet s r f) {L : Line (Cross U V)} (D : Standard axial z L)
    (a : B ≃ U) (b : G ≃ V)
    (ht : v.data.t₁ = t) (hu : v.data.t₂ = u) (hc : v.data.c = c)
    (hd : v.data.d = d) (hl : v.data.a' = l) :
    Nonempty (InducingChange (Frame.transport a b) (v.orbitLine axial) L) := by
  have hp : Fintype.card T = Fintype.card (Fin t ⊕ Fin u) := by
    rw [← v.data.complex_count,ht,hu,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have hq : Fintype.card A = Fintype.card ((Fin c ⊕ Fin d) ⊕ Fin l) := by
    rw [← v.data.split_count,hc,hd,hl]
    simp
  let p := Fintype.equivOfCardEq hp
  let q := Fintype.equivOfCardEq hq
  have h : ∃ y : Normal (Fin t ⊕ Fin u) ((Fin c ⊕ Fin d) ⊕ Fin l) s r,
      y • v.data.reindex p.symm q.symm = z.data := by
    rw [D.data]
    obtain ⟨h₁,h₂,h₃⟩ := Assignment.base_counts (Fin t) (Fin u) (Fin c) (Fin d) (Fin l)
    simp only [Fintype.card_fin] at h₁ h₂ h₃
    exact Assignment.match_counts _ _ v.data _ p q
      (ht.trans h₁.symm) (hc.trans h₂.symm) (hd.trans h₃.symm)
  obtain ⟨F⟩ := Packet.orbit_change axial p q a b v z h
  exact ⟨F.present D.equiv.toEquiv (fun _ ↦ rfl) D.sign_eq⟩

end BMSZ.Counting.CartanD
