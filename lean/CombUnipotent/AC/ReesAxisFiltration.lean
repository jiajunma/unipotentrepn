import CombUnipotent.AC.ReesAxisRead
import CombUnipotent.AC.ReesLaurentImage

/-! # Identification of the iterated quotient with a good symbol on the prescribed module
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

include hp hq hc hi hu hd hk in
theorem axis_filtration (hf : Orbit.finiteOver ι (atZero σ.toRingHom hs (finalFibre p q h) hz))
    (b : ℤ) (hb : ∀ x : M, ∀ i ≤ b, j x i = 0)
    (hex : ∀ z : X, ∃ i : ℤ, z ∈ laurentSpace j.range i)
    (hfin : ∀ x : M, (Function.support (j x)).Finite)
    (hg : ∀ x : M, ∀ i : ℤ, (fun n : ℤ ↦ if n = i then j x i else 0) ∈ j.range) :
    let W := atZero σ.toRingHom hs (finalFibre p q h) hz
    letI := Module.compHom W (ambient ι)
    ∃ (F : HC.Filtration N) (e : W ≃ₗ[Poly V] F.levels.Gr),
      ∀ g w, e (move u W g w) = F.good.graded g (e w) := by
  have ht : ∀ z ∈ j.range, (fun i : ℤ ↦ z (i-1)) ∈ j.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨p x,funext (hp x)⟩
  have hb' : ∀ z ∈ j.range, ∀ i ≤ b, z i = 0 := by
    rintro _ ⟨x,rfl⟩
    exact hb x
  have hd' : ∀ a : Q.g, ∀ z ∈ j.range, (fun i : ℤ ↦ N.D a (z (i-1))) ∈ j.range := by
    rintro a _ ⟨x,rfl⟩
    exact ⟨Module.toAddMonoidEnd A M (D a) x,funext (hd a x)⟩
  have hk' : ∀ g, ∀ z ∈ j.range, (fun i : ℤ ↦ N.K g (z i)) ∈ j.range := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨Module.toAddMonoidEnd A M (v g : A) x,funext (hk g x)⟩
  let F := laurentLayers N j.range b ht hb' hd'
  have he := laurent_exhaust N j.range b ht hb' hd' hex
  have hr := laurent_image N j.range b ht hb' hd' hex
    (by rintro _ ⟨x,rfl⟩; exact hfin x) (by rintro _ ⟨x,rfl⟩; exact hg x)
  have hst := laurent_stable N j.range b ht hb' hd' hk'
  obtain ⟨hF,e,_,heq⟩ := axis_read σ hs p q h hz j hp hq hc N D v ι u hi hu hd hk hf
    F he b hr (fun _ ↦ rfl) hst
  exact ⟨⟨F,hF,fun _ ↦ rfl⟩,e,heq⟩

end BMSZ.AC.Rees
