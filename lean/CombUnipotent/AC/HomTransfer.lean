import CombUnipotent.AC.HomStrings
import CombUnipotent.AC.TransferRelations
import CombUnipotent.Theory.JAMSLinearIndependence
import CombUnipotent.Analysis.IntegralTenCharacter

/-!
# Central kernels under ideal transfer and the action on the full lift

Only a central kernel inclusion is used. Neither ideal is assumed maximal.
On the quotient it suffices to intertwine the large matrix units.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

open Module Howe Howe.JointTest Analysis.SectionTen.Moment Fock IdealTransfer
open Theory Theory.Paper.JAMS.Family Analysis.SectionTen.InductionStep
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock

variable {n N : ℕ} {E V M T : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup T] [Module ℂ T] {H : ClassicalSpace E}
  (b : Darboux H (Fin N × Fin n)) {ρ : E →ₗ[ℂ] End ℂ V} (h : Quantization.CCR H ρ)
  (d : Family.linear.U n →ₐ[ℂ] End ℂ M) (q : V →ₗ[ℂ] M →ₗ[ℂ] T)

/-- The two-sided transfer contains the required central kernel even if
the transfer is the whole algebra. -/
theorem hom_kernel_transfer {a c : List ℤ} (ha : a.length = n) (hc : c.length = N)
    (he : (c : Multiset ℤ) = UnitaryLift.row (N-n) + (a : Multiset ℤ))
    (J : TwoSidedIdeal (Family.linear.U n)) (hJ : Family.linear.kernel n a ⊆ J) :
    Family.linear.kernel N c ⊆
      transfer (rightAct b h) J (leftAct b h) (commute_actions b h) := by
  obtain ⟨hn,l,s,el,es,hp,ht⟩ := integral_coordinates ha hc he
  intro u hu
  obtain ⟨x,rfl,hx⟩ := (linear_kernel_iff hc u).mp hu
  obtain ⟨y,hy⟩ := restrict_center hn (rhoTail N n) x
  apply (mem_transfer _ _ _ _ _).mpr
  rw [transfer_restriction b h hn hy]
  have hz : linearChar n a y = 0 := by
    rw [es,← hy l s hp ht,← el,hx]
  exact incoming_mem _ J (hJ ((linear_kernel_character ha y).mpr hz))

variable (e : Family.linear.U N →ₐ[ℂ] End ℂ T)

omit [FiniteDimensional ℂ E] in
theorem intertwine_words
    (he : ∀ i j v m, e (generator i j) (q v m) = q (leftMap b h (generator i j) v) m)
    (u : Family.linear.U N) : ∀ v m, e u (q v m) = q (leftMap b h u v) m := by
  induction u using matrix_induction with
  | gen i j => exact he i j
  | scalar z =>
    intro v m
    rw [Algebra.algebraMap_eq_smul_one,map_smul,map_smul,map_one,map_one,
      LinearMap.smul_apply,LinearMap.smul_apply,one_apply_eq_self,one_apply_eq_self,
      map_smul,LinearMap.smul_apply]
  | add x y hx hy =>
    intro v m
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hx,hy,map_add,
      LinearMap.add_apply]
  | mul x y hx hy =>
    intro v m
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,hy,hx]

theorem hom_infinitesimal (hq : Diagonal (rightAct b h) (weyl h).algebra.val d q)
    (hs : Submodule.span ℂ (Set.range (fun z : V × M ↦ q z.1 z.2)) = ⊤)
    (hev : ∀ i j v m, e (generator i j) (q v m) = q (leftMap b h (generator i j) v) m)
    {a c : List ℤ} (ha : a.length = n) (hc : c.length = N)
    (he : (c : Multiset ℤ) = UnitaryLift.row (N-n) + (a : Multiset ℤ))
    (hd : Infinitesimal d (Center n).val (linearChar n a)) :
    Infinitesimal e (Center N).val (linearChar N c) := by
  intro x t
  have hχ : e x.val = linearChar N c x • (1 : End ℂ T) := by
    apply LinearMap.ext_on_range hs
    rintro ⟨v,m⟩
    rw [LinearMap.smul_apply,one_apply_eq_self,intertwine_words b h q e hev]
    exact hom_integral_parameter b h d q hq ha hc he hd x v m
  change e x.val t = _
  rw [hχ,LinearMap.smul_apply,one_apply_eq_self]

end BMSZ.AC.TypeA
