import CombUnipotent.AC.ReesRationalComparison
import CombUnipotent.AC.ReesSliceSupport
import CombUnipotent.AC.ReesNilpotentCover

/-! # The comparison on the full nilpotent locus of the Cartan slice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.Orbit.Levi BMSZ.AC.Orbit Cycle Cayley.KS
open scoped Fibres

universe w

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
    {n : ℕ} (ho : overZero σ.toRingHom hs (onSet ι (nilpotentPoints Q n))
      (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))))

include hi hj hu hr hc ha hb hk ho in
theorem nilpotent_specialization :
    ∃ (hx : killed σ.toRingHom (finalFibre p q h)) (hy : killed σ.toRingHom (finalFibre q p h.symm)),
      let X := atZero σ.toRingHom hs _ hx
      let Y := atZero σ.toRingHom hs _ hy
      withinSet ι (rationalDomain s u) (nilpotentPoints Q n) X ∧
      withinSet ι (rationalDomain s u) (nilpotentPoints Q n) Y ∧
      points ι X = points ι Y ∧ symbolSupport ι X = symbolSupport ι Y ∧
      sameClass.{w} (withinSet ι (rationalDomain s u) (points ι X)) X Y := by
  have := Affine.finite_type Q
  obtain ⟨hx,hy,hf,hg,hp,he⟩ := rational_comparison.{w}
    s σ hs v u hu p q h hi hj hr ι (fun g ↦ Affine.action s g) hc
    (nilpotent_cover s n) a b ha hb hk ho
  exact ⟨hx,hy,hf,hg,hp,Set.Subset.antisymm
    (symbolSupport_mono ι _ hf.2.1 hg.2.1 hp.le)
    (symbolSupport_mono ι _ hg.2.1 hf.2.1 hp.ge),he⟩

end BMSZ.AC.Rees
