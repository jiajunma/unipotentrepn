import CombUnipotent.LeviExtension.EffectiveOrbit

/-! # The full algebra of the source coordinates after adjoining regular coefficients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment
variable {G S V : Type} [Group G] [CommRing S] [Algebra ℂ S]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
  (φ : Poly (middle Q E) →ₐ[ℂ] S) {T : Subalgebra ℂ (G → S)} {c d : S}

theorem source_mem (h : ∀ p, (∀ y, ev y p = 0) → φ p = 0)
    (hc : Function.const G c ∈ T) (ht : inside T (wittSymbol hE s φ c))
    (p : Poly (middle Q E)) :
    Function.const G (φ p) ∈ combined (CoverRing.ring s) T := by
  have hm := source_in_symbol (middleLift hE) (grading hE)
    (fun g ↦ (s.rep g).conjAlgEquiv ℂ) (middle_injective hE)
    (target_le (CoverRing.ring s) T hc)
    (fun l y ↦ regular_mem _ T (inverse_regular s l y))
    (ht.mono (target_le (CoverRing.ring s) T))
  induction p using MvPolynomial.induction_on with
  | C r =>
    change Function.const G (φ (algebraMap ℂ _ r)) ∈ _
    rw [φ.commutes]
    exact (combined (CoverRing.ring s) T).algebraMap_mem r
  | add p q hp hq =>
    rw [map_add]
    exact (combined (CoverRing.ring s) T).add_mem hp hq
  | mul_X p l hp =>
    rw [map_mul,← matrixAt_entry φ h l]
    exact (combined (CoverRing.ring s) T).mul_mem hp (hm l)

theorem constants_mem (h : ∀ p, (∀ y, ev y p = 0) → φ p = 0)
    (hc : Function.const G c ∈ T) (hd : Function.const G d ∈ T)
    (ht : inside T (wittSymbol hE s φ c))
    (hg : Algebra.adjoin ℂ (Set.range φ ∪ {c,d}) = ⊤) :
    ∀ a, Function.const G a ∈ combined (CoverRing.ring s) T := by
  let B := combined (CoverRing.ring s) T
  suffices hB : ⊤ ≤ B.comap (Pi.constAlgHom ℂ G S) from fun _ ↦ hB trivial
  rw [← hg]
  apply Algebra.adjoin_le
  rintro a (⟨p,rfl⟩|rfl|rfl)
  · exact source_mem hE s φ h hc ht p
  · exact target_le _ T hc
  · exact target_le _ T hd

end BMSZ.Theory.LeviExtension.Effective
