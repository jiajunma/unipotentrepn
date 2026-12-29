import CombUnipotent.AC.DegreeCut
import CombUnipotent.AC.SpecialFibre
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! # Nilpotent boundary torsion for a commutative special fibre -/

noncomputable section

namespace BMSZ.AC.Saturation
open Module

variable {B A : Type} [Ring B] [CommRing A]


namespace SpecialFibre

variable {z : Parameter B} (p : SpecialFibre z A) (I : Ideal A)

/-- G₀/G₁ is the whole torsion-free quotient for the chosen boundary. -/
def base : Base z (I.comap p.reduce) (A ⧸ torsion I) where
  reduce := (Ideal.Quotient.mk (torsion I)).comp p.reduce
  onto := (Ideal.Quotient.mk_surjective).comp p.onto
  kernel x := (p.torsion_iff I x).trans Ideal.Quotient.eq_zero_iff_mem.symm

theorem lift_over {P : Type} [CommRing P] [Algebra P (A ⧸ torsion I)] {f : P}
    (h : ∃ a ∈ I, Ideal.Quotient.mk (torsion I) a = algebraMap P (A ⧸ torsion I) f) :
    (p.base I).over f := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,rfl⟩ := p.onto a
  exact ⟨b,ha,e⟩

theorem separated [IsNoetherianRing B] [IsNoetherianRing Bᵐᵒᵖ] (hp : Prime B)
    (h : ∃ a ∈ I, ¬ IsNilpotent a) : z.Separated (I.comap p.reduce) := by
  obtain ⟨a,ha,hn⟩ := h
  obtain ⟨b,rfl⟩ := p.onto a
  apply z.separated _ hp
  refine ⟨b,ha,fun m hm ↦ hn ⟨m,?_⟩⟩
  rw [← map_pow]
  exact (p.kernel _).mp hm

end SpecialFibre

/-- Issue 299. The compact form of the saturation criterion. The polynomial
ring may be replaced by any Noetherian domain with the same divisibility law. -/
def NilpotentTorsion (B : Type) [Ring B] (A : Type) [CommRing A] : Prop :=
  ∀ [IsNoetherianRing B] [IsNoetherianRing Bᵐᵒᵖ]
    (z : Parameter B) (p : SpecialFibre z A) (I : Ideal A),
    Prime B → Nonempty (Degrees z (I.comap p.reduce)) → (∃ x ∈ I, ¬ IsNilpotent x) →
    ∀ (P : Type) [CommRing P] [IsDomain P] [DecompositionMonoid P] [IsNoetherianRing P]
      [Algebra P (A ⧸ torsion I)] [Module.Finite P (A ⧸ torsion I)]
      [Module.IsTorsionFree P (A ⧸ torsion I)] (f g : P), f ≠ 0 → g ≠ 0 → IsRelPrime f g →
    (∃ a ∈ I, Ideal.Quotient.mk (torsion I) a = algebraMap P (A ⧸ torsion I) f) →
    (∃ a ∈ I, Ideal.Quotient.mk (torsion I) a = algebraMap P (A ⧸ torsion I) g) →
    ∃ r : ℕ, (torsion I)^(r+1) = ⊥

theorem nilpotent_torsion (B : Type) [Ring B]
    (A : Type) [CommRing A] : NilpotentTorsion B A := by
  rintro _ _ z p I hp ⟨D⟩ hI P _ _ _ _ _ _ _ f g hf _ hfg ha hb
  obtain ⟨r,hr⟩ := (p.base I).eventual hf hfg (p.lift_over I ha) (p.lift_over I hb)
  exact ⟨r,p.nilpotent_of_le I (D.bound (p.separated I hp hI) hr)⟩

end BMSZ.AC.Saturation
