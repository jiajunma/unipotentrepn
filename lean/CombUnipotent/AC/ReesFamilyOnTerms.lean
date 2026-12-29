import CombUnipotent.AC.ReesFamilyComparison
import CombUnipotent.AC.ReesFullComparison

/-! # Family comparison without generation of the operator kernel
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.Orbit.Levi BMSZ.AC.Orbit Cycle Cayley.KS
open scoped Fibres
open Analysis.SectionTen.HarishChandra

universe w

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q)
variable {A R M : Type} [Ring A] [Ring R] [Algebra ℂ A] [Algebra ℂ R]
    [AddCommGroup M] [Module A M]
    (σ : A →ₐ[ℂ] R) (hs : Function.Surjective σ)
    (v : G →* Aˣ) (u : G →* Rˣ) (hu : ∀ g, σ (v g) = (u g : R))
    (p q : End A M) (h : Commute p q) [IsNoetherian A M]
    (hi : Function.Injective p) (hj : Function.Injective q)
    (hr : rationalDomain s v (ModuleCat.of A M))

variable [FiniteDimensional ℂ V]
    (ι : Affine.RingOf Q →ₐ[ℂ] R)
    (hc : ∀ g a, ι (Affine.action s g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))

include hi hj hu hr hc in
theorem family_on_terms
    (hz : killed σ.toRingHom (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))))
    (hk : killed σ.toRingHom (ModuleCat.of A (layer (p * q).range (p.range ⊓ q.range))))
    (a b : A) (ha : ∀ x : M, p x = a • x) (hb : ∀ x : M, q x = b • x)
    (hg : Algebra.adjoin ℂ (Set.range ι ∪ Set.range fun g : G ↦ (u g : R)) = ⊤)
    (hK : ClassicalCover s) (hf : familyTypes a b v (ModuleCat.of A M))
    (he : positiveDegrees ι (atZero σ.toRingHom hs (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))) hz)) :
    ∃ (hx : killed σ.toRingHom (finalFibre p q h)) (hy : killed σ.toRingHom (finalFibre q p h.symm)),
      let X := atZero σ.toRingHom hs _ hx
      let Y := atZero σ.toRingHom hs _ hy
      withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V)) X ∧
      withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V)) Y ∧
      points ι X = points ι Y ∧
      sameClass.{w} (withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V))) X Y ∧
      sameClass.{w} (withinSet ι (rationalDomain s u) (points ι X)) X Y ∧
      symbolSupport ι X = symbolSupport ι Y ∧
      ∀ xs : DualPart, symbolSupport ι X ⊆ shapeClosure Q xs →
        ∃ z : KGroup s xs, realizes s ι u xs X z ∧ realizes s ι u xs Y z := by
  have ht := @origin_types V G _ _ _ Q s A R M _ _ _ _ _ _ σ hs v u hu p q hr _ a b ha hb hK hf hz
  have : Module.Finite A (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))) :=
    inferInstanceAs (Module.Finite A (M ⧸ (p.range ⊔ q.range)))
  have := finite_at_zero σ.toRingHom hs _ hz
  have hr' := rational_at_zero s u σ hs v hu _ hz
    (quot_member (rational_stable s v).1 hr (p.range ⊔ q.range))
  have fin := finite_on_slice s ι u _ hc hr' hg
  exact complete_comparison.{w} s σ hs v u hu p q h hi hj hr ι hc hk
    ⟨hz,graded_cone s ι u _ hc fin hr' ht he⟩

end BMSZ.AC.Rees
