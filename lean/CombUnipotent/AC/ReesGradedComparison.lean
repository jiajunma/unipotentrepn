import CombUnipotent.AC.ReesGradedCone
import CombUnipotent.AC.ReesHomogeneousComparison

/-! # Top fibres of both specializations for a graded origin of finite compact multiplicity
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.Orbit.Levi BMSZ.AC.Orbit Cycle Cayley.KS
open scoped Fibres
open Analysis.SectionTen.HarishChandra

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q)
variable {A R M : Type} [Ring A] [Ring R] [Algebra ℂ A] [Algebra ℂ R]
    [AddCommGroup M] [Module A M]
    (σ : A →ₐ[ℂ] R) (hs : Function.Surjective σ)
    (v : G → Aˣ) (u : G →* Rˣ) (hu : ∀ g, σ (v g) = (u g : R))
    (p q : End A M) (h : Commute p q) [IsNoetherian A M]
    (hi : Function.Injective p) (hj : Function.Injective q)
    (hr : rationalDomain s v (ModuleCat.of A M))

variable [FiniteDimensional ℂ V]
    (ι : Affine.RingOf Q →ₐ[ℂ] R)
    (hc : ∀ g a, ι (Affine.action s g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))
    (a b : A) (ha : ∀ x : M, p x = a • x) (hb : ∀ x : M, q x = b • x)
    (hk : ∀ z : A, σ z = 0 → ∃ c d : A, z = c * a + d * b)
    (hz : killed σ.toRingHom (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))))
    (hf : finiteOver ι (atZero σ.toRingHom hs (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))) hz))
    (ht : FiniteTypes (operators u (atZero σ.toRingHom hs (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))) hz)))
    (he : positiveDegrees ι (atZero σ.toRingHom hs (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))) hz))

include hi hj hu hr hc ha hb hk hf ht he in
theorem graded_specialization :
    ∃ (hx : killed σ.toRingHom (finalFibre p q h)) (hy : killed σ.toRingHom (finalFibre q p h.symm)),
      let X := atZero σ.toRingHom hs _ hx
      let Y := atZero σ.toRingHom hs _ hy
      symbolSupport ι X = symbolSupport ι Y ∧
      ∀ xs : DualPart, symbolSupport ι X ⊆ shapeClosure Q xs →
        ∃ z : KGroup s xs, realizes s ι u xs X z ∧ realizes s ι u xs Y z := by
  have hr' := rational_at_zero s u σ hs v hu _ hz
    (quot_member (rational_stable s v).1 hr (p.range ⊔ q.range))
  have ho : overZero σ.toRingHom hs (onSet ι (nilpotentPoints Q (finrank ℂ V)))
      (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))) :=
    ⟨hz,graded_cone s ι u _ hc hf hr' ht he⟩
  exact homogeneous_specialization s σ hs v u hu p q h hi hj hr ι hc a b ha hb hk ho

end BMSZ.AC.Rees
