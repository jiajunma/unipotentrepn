import CombUnipotent.AC.ReesAxisFiltration
import CombUnipotent.AC.ReesLieCutoff
import CombUnipotent.AC.ReesClearSingleton

/-! # The graded Laurent localization recognizes the actual symbol quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical
open ClassicalSpace ClassicalSpace.PolarOrbit OrbitFibre.Regular
open Filtered

variable {A R M : Type} [Ring A] [Ring R] [Algebra ℂ A] [Algebra ℂ R]
    [AddCommGroup M] [Module A M]
    (σ : A →ₐ[ℂ] R) (hs : Function.Surjective σ) (p q : End A M) (h : Commute p q)
    (hz : killed σ.toRingHom (finalFibre p q h))
    {X : Type} [AddCommGroup X] [Module ℂ X]
    (j : underlying (algebraMap ℂ A) (ModuleCat.of A M) →ₗ[ℂ] (ℤ → X))
    (hp : ∀ x : M, ∀ i, j (p x) i = j x (i-1))
    (hq : ∀ x : M, j (q x) = 0)
    (hc : ∀ x : M, j x = 0 → ∃ n : ℕ, (p ^ n) x ∈ q.range)
    {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} {s : Cover G Q} [FiniteDimensional ℂ V]
    (N : HC s X) (D : Q.g →ₗ[ℂ] A) (v : G →* Aˣ)
    (ι : Affine.RingOf Q →ₐ[ℂ] R) (u : G →* Rˣ)
    (hi : ∀ l, ι (Affine.coordinate Q l) = σ (D (HC.direction Q l)))
    (hu : ∀ g, σ (v g : A) = (u g : R))
    (hd : ∀ a : Q.g, ∀ x : M, ∀ i, j (D a • x : M) i = N.D a (j x (i-1)))
    (hk : ∀ g : G, ∀ x : M, ∀ i, j ((v g : A) • x : M) i = N.K g (j x i))
    (a b : A) (pa : ∀ x : M, p x = a • x) (qb : ∀ x : M, q x = b • x)
    [Module.Finite (lieAlgebraPart a b D) M]

include hp hq hc hi hu hd hk pa qb in
/-- Denominator clearing for every finite Laurent sum expresses surjectivity
on the punctured line. The kernel condition gives injectivity there. -/
theorem laurent_localized (hf : Orbit.finiteOver ι (atZero σ.toRingHom hs (finalFibre p q h) hz))
    (hl : ∀ z : ℤ → X, (Function.support z).Finite →
      ∃ (n : ℕ) (x : M), ∀ i : ℤ, j x i = z (i-n))
    (hsum : ∀ x : M, (Function.support (j x)).Finite)
    (hg : ∀ x : M, ∀ i : ℤ, (fun n : ℤ ↦ if n = i then j x i else 0) ∈ j.range) :
    let W := atZero σ.toRingHom hs (finalFibre p q h) hz
    letI := Module.compHom W (ambient ι)
    ∃ (F : HC.Filtration N) (e : W ≃ₗ[Poly V] F.levels.Gr),
      ∀ g w, e (move u W g w) = F.good.graded g (e w) := by
  let cm := Module.compHom M (algebraMap ℂ A)
  let tw : IsScalarTower ℂ A M := IsScalarTower.of_compHom ℂ A M
  have hp' : ∀ x : M, ∀ i, j (a • x : M) i = j x (i-1) := by
    intro x i
    rw [← pa,hp]
  have hq' : ∀ x : M, j (b • x : M) = 0 := by
    intro x
    rw [← qb,hq]
  obtain ⟨c,hb⟩ := @lie_cutoff A M X Q.g _ _ _ _ cm tw _ _ _ _
    a b D j inferInstance (fun l ↦ N.D l) hp' hq' hd hsum
  have hex : ∀ z : X, ∃ i : ℤ, z ∈ laurentSpace j.range i := fun z ↦ clear_singleton j hl z
  exact axis_filtration σ hs p q h hz j hp hq hc N D v ι u hi hu hd hk hf c hb hex hsum hg

end BMSZ.AC.Rees
