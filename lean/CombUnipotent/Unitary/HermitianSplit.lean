import CombUnipotent.Unitary.DefiniteMatch

/-! # An orthogonal positive and negative decomposition from inertia -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace Isometry
open Hermitian

def Regular (Q : Hermitian V) : Prop := ∀ x, (∀ y, Q.B x y = 0) → x = 0

theorem Regular.rad (h : Regular Q) : Q.rad ⊤ = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  exact h x (fun y ↦ hx.2 y trivial)

structure Splitting (Q : Hermitian V) where
  P : Submodule ℂ V
  U : Submodule ℂ V
  pos : Q.Definite 1 P
  neg : Q.Definite (-1) U
  orth : P ≤ Q.perp U
  sum : IsCompl P U
  dims : (finrank ℂ P,finrank ℂ U) = Q.indices ⊤

theorem split [FiniteDimensional ℂ V] (h : Regular Q) : Nonempty (Splitting Q) := by
  obtain ⟨P,hp,hp',hd⟩ := Q.index_witness 1 ⊤
  let M := ⊤ ⊓ Q.perp P
  obtain ⟨U,hu,hu',he⟩ := Q.index_witness (-1) M
  let L := M ⊓ Q.perp U
  have hi : L ≤ Q.perp L := by
    apply isotropic
    intro x hx
    have ha := hp'.maximal hp hd hx.1
    have hb := hu'.maximal hu he hx
    linarith
  have hs : P ⊔ (U ⊔ L) = ⊤ := by rw [show U ⊔ L = M from hu'.split hu]; exact hp'.split hp
  have ho : P ≤ Q.perp U := perp_comm.mpr (hu.trans inf_le_right)
  have hl : L ≤ Q.perp ⊤ := by
    rw [← hs,perp_sup,perp_sup]
    exact le_inf (le_trans inf_le_left inf_le_right) (le_inf inf_le_right hi)
  have hz : L = ⊥ := le_bot_iff.mp fun x hx ↦ h x (fun y ↦ hl hx y trivial)
  rw [hz,sup_bot_eq] at hs
  have hdis := hp'.disjoint ho
  refine ⟨⟨P,U,hp',hu',ho,⟨hdis,codisjoint_iff.mpr hs⟩,Prod.ext hd ?_⟩⟩
  have hdim := Q.index_rank ⊤
  rw [h.rad,finrank_bot,add_zero,← hs,dim_sup hdis] at hdim
  change finrank ℂ U = Q.index (-1) ⊤
  rw [hs] at hdim
  omega

def Splitting.assemble (s : Splitting Q) : (s.P × s.U) ≃ₗ[ℂ] V :=
  Submodule.prodEquivOfIsCompl _ _ s.sum

theorem Splitting.form (s : Splitting Q) (x y : s.P × s.U) :
    Q.B (s.assemble x) (s.assemble y) = Q.B x.1 y.1 + Q.B x.2 y.2 := by
  change Q.B (x.1.val+x.2.val) (y.1.val+y.2.val) = _
  rw [Q.add,Q.add_right,Q.add_right,s.orth x.1.property _ y.2.property,
    Q.swap_zero (s.orth y.1.property _ x.2.property),add_zero,zero_add]

end Isometry

end BMSZ.TypeA.Induction
