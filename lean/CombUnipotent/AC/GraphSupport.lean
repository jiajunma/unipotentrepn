import CombUnipotent.AC.GraphLocalization
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Testing torsion at closed points of an affine algebra -/

noncomputable section

namespace BMSZ.AC.Graph
open TensorProduct
open scoped TensorProduct Classical

variable {k R A U : Type} [Field k] [CommRing R] [CommRing A] [Algebra k A]
  [AddCommGroup U] [Module A U]

theorem point_torsion [IsAlgClosed k] [Algebra.FiniteType k A] (q : A) (x : U)
    (h : ∀ e : A →ₐ[k] k, e q ≠ 0 → ∃ a, e a ≠ 0 ∧ a • x = 0) :
    ∃ n : ℕ, q ^ n • x = 0 := by
  let J : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A U x)
  have hj (a : A) : a ∈ J ↔ a • x = 0 := Iff.rfl
  suffices q ∈ J.radical by
    obtain ⟨n,hn⟩ := this
    exact ⟨n,(hj _).mp hn⟩
  let : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  rw [J.radical_eq_jacobson,Ideal.jacobson,Ideal.mem_sInf]
  rintro m ⟨hm,hm'⟩
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  let φ : (A ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  let e := φ.comp (Ideal.Quotient.mkₐ k m)
  have he (a : A) : e a = 0 ↔ a ∈ m := by
    change φ (Ideal.Quotient.mk m a) = 0 ↔ _
    rw [map_eq_zero_iff φ φ.injective,Ideal.Quotient.eq_zero_iff_mem]
  by_contra hq
  obtain ⟨a,ha,hax⟩ := h e (mt (he q).mp hq)
  exact ha ((he a).mpr (hm ((hj a).mpr hax)))

variable [Algebra R A] (k R) (M : Type) [AddCommGroup M] [Module R M]

/-- Flat principal neighborhoods are needed only over the part of the
source support that meets the given principal open. -/
def Along (q : A) : Prop :=
  ∀ e : A →ₐ[k] k, e q ≠ 0 →
    (∀ r ∈ Module.annihilator R M, e (algebraMap R A r) = 0) →
      ∃ g : A, e g ≠ 0 ∧ Module.Flat R (Localization.Away g)

theorem Along.torsion [IsAlgClosed k] [Algebra.FiniteType k A] {q : A}
    (H : Along k R M q) (x : U)
    (ha : ∀ r ∈ Module.annihilator R M, algebraMap R A r • x = 0)
    (hb : ∀ g : A, Module.Flat R (Localization.Away g) →
      (1 : Localization.Away g) ⊗ₜ[A] x = 0) :
    ∃ n : ℕ, q ^ n • x = 0 := by
  apply point_torsion (k := k)
  intro e hq
  by_cases he : ∀ r ∈ Module.annihilator R M, e (algebraMap R A r) = 0
  · obtain ⟨g,hg,hf⟩ := H e hq he
    obtain ⟨n,hn⟩ := (away_zero g _).mp (hb g hf)
    exact ⟨g ^ n,by rw [map_pow]; exact pow_ne_zero _ hg,hn⟩
  · push Not at he
    obtain ⟨r,hr,hne⟩ := he
    exact ⟨_,hne,ha r hr⟩

end BMSZ.AC.Graph
