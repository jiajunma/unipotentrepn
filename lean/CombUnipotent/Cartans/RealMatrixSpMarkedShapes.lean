import CombUnipotent.Cartans.RealMatrixSpMarkedMatch
import CombUnipotent.Cartans.SpTable

/-! # All and only the Cartan shapes for a fixed real symplectic space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeSpModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Regular Standard CartanSp CartanSp.Langlands
open Cartans Orbit Symbols Continuation
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {n : ℕ} {H H' : Subgroup (V ≃ₗ[ℂ] V)}

theorem chart_eq {t s r : ℕ} {A : Type} {B D : Chart t s r A}
    (he : B.ε = D.ε) (hd : B.d = D.d) : B = D := by
  rcases B with ⟨⟨e,d,_,_⟩,_,_⟩
  rcases D with ⟨⟨f,c,_,_⟩,_,_⟩
  change e = f at he
  change d = c at hd
  subst f c
  rfl

structure Input (C : ClassicalSpace V) (n : ℕ) : Prop where
  he : C.ε = -1
  hd : C.d = -1
  hs : C.gradingSignature = (n,n)

abbrev At (C : ClassicalSpace V) (H : Subgroup (V ≃ₗ[ℂ] V)) (x : CartanSp.Shape n) :=
  Standard.Position C H (Chart.realSympl x.pairs x.planes (Fin x.split))

namespace Input
variable (d : Input C n)

include d in
theorem exists_at (x : CartanSp.Shape n) : ∃ H, IsCartan C H ∧ Nonempty (At C H x) := by
  apply ((Chart.realSympl x.pairs x.planes (Fin x.split)).occurs d.he d.hd).mpr
  have h := Standard.Signs.sp_signature x.pairs x.planes (Fin x.split)
  rw [Fintype.card_fin,add_right_comm, x.size] at h
  exact d.hs.trans h.symm

def presentation (x : CartanSp.Shape n) : Σ H, At C H x :=
  Classical.choice (by
    obtain ⟨H,_,⟨a⟩⟩ := d.exists_at x
    exact ⟨H,a⟩)

include d in
theorem complete : IsCartan C H ↔ ∃ x : CartanSp.Shape n, Nonempty (At C H x) := by
  have hh : Even (finrank ℂ V) := by
    rw [← C.gradingSignature_sum,d.hs]
    exact Even.add_self _
  constructor
  · intro h
    obtain ⟨t,s,r,a,B,⟨p⟩⟩ := (cartan_iff hh).mp h
    have hr := p.single_color d.hd
    subst r
    have he : B = Chart.realSympl t s (Fin a) :=
      chart_eq (p.he.symm.trans d.he) (p.hd.symm.trans d.hd)
    subst B
    have hx := (Standard.Signs.sp_signature t s (Fin a)).symm.trans (p.signature.symm.trans d.hs)
    rw [Prod.mk.injEq,Fintype.card_fin] at hx
    exact ⟨⟨t,a,s,by omega⟩,⟨p⟩⟩
  · rintro ⟨x,⟨p⟩⟩
    exact p.isCartan
theorem conjugate_iff {x y : CartanSp.Shape n} (p : At C H x) (q : At C H' y) :
    Regular.Orth C H H' ↔ x = y := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨ht,hk,_,ha⟩ := p.unique_shape q (fun _ ↦ p.he) hf
    rw [Fintype.card_fin,Fintype.card_fin] at ha
    exact CartanSp.Shape.ext ht ha hk
  · rintro rfl
    exact p.conjugate q
end Input

end BMSZ.Counting.RealMatrix.TypeSpModel
