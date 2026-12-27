import CombUnipotent.Cayley.Realize
import CombUnipotent.Cayley.Uniqueness

/-! # The two labels of any compatible sl₂ homomorphism coincide -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

open Analysis SYD Moment Moment.Signed

variable {C : ClassicalSpace V} {s : Kind} {xs : DualPart} [FiniteDimensional ℂ V]

namespace Normal

variable (t : Normal C)

/-- The real primitive indices (9.1) are exactly the graded multiplicities
(9.8), for any homomorphism satisfying (9.5). -/
theorem reads (hs : RowType C s 0) {k : ℕ} (hk : t.E ^ k = 0) :
    Reads C t.X (t.e.read k) := by
  obtain ⟨u,hu,he,hr⟩ := realize hs (t.e.read_typed hs k) (t.e.read_signature hk)
  have hm : t.X ∈ Mode.graded.orbit C u.X :=
    orbit_iff.mpr ((real_orbit_iff u.e t.e hu hk).mpr (congrArg point he))
  obtain ⟨f,hf,h⟩ := hm
  rw [← h]
  exact hr.conj u.minus hf

theorem multiplicities (hs : RowType C s 0) (i : ℕ) :
    pair C t.X i = t.e.pair i := by
  obtain ⟨k,hk⟩ := t.raising
  exact ((t.reads hs hk).rows i).trans (t.e.read_value hk i)

theorem locus (hs : RowType C s 0) {k : ℕ} (hk : t.E ^ k = 0) :
    Mode.graded.orbit C t.X = Signed.locus C (point (t.e.read k)) :=
  (locus_eq C t.minus (t.reads hs hk)).symm

theorem fixed_shape (hs : RowType C s 0) (hc : HasColumns t.E xs) :
    Mode.graded.orbit C t.X = (ofReal hs xs (RealClasses.ofMatrix t.e hc)).val := by
  rw [ofReal_eq,RealClasses.label_matrix _ _ hc.kill,t.locus hs hc.kill]

end Normal

attribute [local instance 100] LieRing.ofAssociativeRing

theorem unique_hom {ρ π : Sl →ₗ⁅ℂ⁆ Module.End ℂ V} (h : Compatible C ρ) (k : Compatible C π)
    (he : π Sl.X ∈ Mode.graded.orbit C (ρ Sl.X)) :
    ∃ f ∈ C.compactGroup, ∀ a x, π a (f x) = f (ρ a x) := by
  have ht : k.triple.X ∈ Mode.graded.orbit C h.triple.X := by
    rw [← k.triple.map_X,← h.triple.map_X,k.recover,h.recover]
    exact he
  obtain ⟨f,hf,hm⟩ := Normal.equivalent_graded.mpr ht
  rw [← k.recover,← h.recover]
  exact ⟨f,hf,hm⟩

end BMSZ.Cayley
