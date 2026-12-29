import CombUnipotent.Theory.JAMSShearNorm
import CombUnipotent.Theory.InducedUnitaryHilbert

/-! # Extending the invariant norm across finitely many components -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open InducedUnitary UnitaryLift
open scoped InnerProductSpace

variable {G E I : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (X : Action G) (T : X.V →L[ℂ] E)

/-- The subgroup of the original group preserving a Hilbert seminorm. -/
def preservesNorm : Subgroup G where
  carrier := {g | ∀ v, ‖T (X.act g v)‖ = ‖T v‖}
  one_mem' v := by rw [map_one]; rfl
  mul_mem' := by
    intro g h hg hh v
    rw [map_mul]
    exact (hg (X.act h v)).trans (hh v)
  inv_mem' := by
    intro g hg v
    have h := hg (X.act g⁻¹ v)
    change ‖T ((X.act g * X.act g⁻¹) v)‖ = _ at h
    rw [← map_mul, mul_inv_cancel, map_one] at h
    exact h.symm

/-- The equality of operators allows a central kernel. No invariant
form occurs in this condition on the representatives. -/
def FiniteTranslates (H : Subgroup G) (r : I → G) : Prop :=
  (∃ i, r i = 1) ∧ ∀ g : G, ∃ e : Equiv.Perm I, ∀ i, ∃ h ∈ H,
    X.act (r i * g) = X.act (h * r (e i))

variable [Fintype I] (r : I → G)

def translatedMap : X.V →L[ℂ] PiLp 2 (fun _ : I ↦ E) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ↦ E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ T.comp (operators X (r i)))

theorem translated_apply (v : X.V) (i : I) :
    translatedMap X T r v i = T (X.act (r i) v) := rfl

theorem translated_pair {H : Subgroup G} (hc : FiniteTranslates X H r)
    (hi : H ≤ preservesNorm X T) (g : G) (v w : X.V) :
    ⟪translatedMap X T r (X.act g v), translatedMap X T r (X.act g w)⟫_ℂ =
      ⟪translatedMap X T r v, translatedMap X T r w⟫_ℂ := by
  obtain ⟨e, he⟩ := hc.2 g
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Eq.trans ?_ (Equiv.sum_comp e (fun i ↦
    ⟪translatedMap X T r v i, translatedMap X T r w i⟫_ℂ))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨h, hh, hop⟩ := he i
  have hnorm : ∀ u, ‖T (X.act (r i * g) u)‖ = ‖T (X.act (r (e i)) u)‖ := by
    intro u
    rw [hop, map_mul]
    exact hi hh (X.act (r (e i)) u)
  have hp := pairing_from_norm (T.toLinearMap.comp (X.act (r i * g)))
    (T.toLinearMap.comp (X.act (r (e i)))) hnorm v w
  rw [map_mul] at hp
  exact hp

theorem unitary_of_translates [CompleteSpace E] {H : Subgroup G} (hs : X.Simple)
    (hc : FiniteTranslates X H r) (hi : H ≤ preservesNorm X T)
    (hne : ∃ v, T v ≠ 0) : Unitarizable X := by
  let D : HilbertMap X := {
    E := PiLp 2 (fun _ : I ↦ E)
    embed := translatedMap X T r
    invariant := translated_pair X T r hc hi }
  obtain ⟨v, hv⟩ := hne
  obtain ⟨i, hi⟩ := hc.1
  apply D.unitarizable_of_simple hs (x := v)
  intro h
  have h' : T (X.act (r i) v) = 0 :=
    congrArg (fun a : PiLp 2 (fun _ : I ↦ E) ↦ a i) h
  rw [hi, map_one] at h'
  exact hv h'

end BMSZ.Theory.Paper.JAMS.RankTwo
