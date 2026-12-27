import CombUnipotent.Cartans.FamilyLines
import CombUnipotent.Cartans.SpTable

/-! # Symplectic stabilizers and signs at arbitrary representatives -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB Cartans Orbit Symbols Continuation
open scoped Classical

variable {T A I J B G U V : Type} {t u c d l k : ℕ} {m : Bool}

namespace ParameterFrame

variable {e : B ⊕ G ≃ Space T A k} {f : U ⊕ V ≃ Space I J k}
  [Fintype T] [Fintype I] [Fintype B] [Fintype G] [Fintype U] [Fintype V]

theorem orbit_change (p : T ≃ I) (q : A ≃ J) (b : B ≃ U) (c : G ≃ V)
    (v : ParameterFrame m e) (z : ParameterFrame m f)
    (h : ∃ y : Normal I J k, y • v.data.reindex p.symm q.symm = z.data) :
    Nonempty (InducingChange (Frame.transport b c) v.orbitLine z.orbitLine) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨u,hu⟩ := match_exists p q b c v z a ha
  let N := fun g ↦ a * moveNormal p q g * a⁻¹
  have hon : Function.Surjective N :=
    (MulAut.conj a).surjective.comp (moveNormal_onto p q)
  refine compare_returns (χ := (imSign _ _ _).comp v.conjugate)
    (ψ := (imSign _ _ _).comp z.conjugate) v.returns_iff z.returns_iff
    (Frame.transport b c) u N hon (match_square p q b c v z a ha u hu) ?_
  intro x y hy
  have hg : z.Returns y.val (N (v.conjugate x)) := by
    rw [hy]
    exact (match_square p q b c v z a ha u hu _ _).mp (v.returns_conjugate x)
  change imSign _ _ _ (z.conjugate y) = imSign _ _ _ (v.conjugate x)
  have hr : imSign I J k (moveNormal p q (v.conjugate x)) = imSign T A k (v.conjugate x) :=
    moveReal_sign p q (expand (v.conjugate x))
  rw [← z.unique _ _ hg,← hr]
  unfold N
  rw [map_mul,map_mul,mul_comm (imSign _ _ _ a),mul_assoc,← map_mul,mul_inv_cancel,
    map_one,mul_one]

end ParameterFrame

theorem compare_lines [Fintype T] [Fintype A] [Fintype B] [Fintype G] [Fintype U] [Fintype V]
    {e : B ⊕ G ≃ Space T A k} {f : U ⊕ V ≃ LayoutAxes t u c d l k}
    (v : ParameterFrame m e) (z : ParameterFrame m f) {L : Line (Cross U V)} (D : Ordered z L)
    (a : B ≃ U) (b : G ≃ V)
    (ht : v.data.t₁ = t) (hu : v.data.t₂ = u) (hc : v.data.c = c)
    (hd : v.data.d = d) (hl : v.data.a' = l) :
    Nonempty (InducingChange (Frame.transport a b) v.orbitLine L) := by
  have hp : Fintype.card T = Fintype.card (Fin t ⊕ Fin u) := by
    rw [← v.data.complex_count,ht,hu,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have hq : Fintype.card A = Fintype.card ((Fin c ⊕ Fin d) ⊕ Fin l) := by
    rw [← v.data.split_count,hc,hd,hl]
    simp
  let p := Fintype.equivOfCardEq hp
  let q := Fintype.equivOfCardEq hq
  have h : ∃ y : Normal (Fin t ⊕ Fin u) ((Fin c ⊕ Fin d) ⊕ Fin l) k,
      y • v.data.reindex p.symm q.symm = z.data := by
    rw [data_orbit,D.data]
    obtain ⟨h₁,h₂,h₃⟩ := Assignment.base_counts (Fin t) (Fin u) (Fin c) (Fin d) (Fin l)
    simp only [Fintype.card_fin] at h₁ h₂ h₃
    exact Assignment.match_counts _ _ v.data _ p q
      (ht.trans h₁.symm) (hc.trans h₂.symm) (hd.trans h₃.symm)
  obtain ⟨F⟩ := ParameterFrame.orbit_change p q a b v z h
  exact ⟨F.present D.equiv.toEquiv (fun _ ↦ rfl) D.sign_eq⟩

end BMSZ.Counting.CartanSp
