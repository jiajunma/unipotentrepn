import CombUnipotent.AC.ReesAxisCoordinate
import CombUnipotent.AC.ReesAxisCompact
import CombUnipotent.AC.ReesAxisFinite
import CombUnipotent.AC.ReesAxisProjectionKernel
import CombUnipotent.AC.ReesReadFiltration

/-! # The iterated quotient is the equivariant symbol of the given exhaustive layers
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
theorem axis_read (hf : Orbit.finiteOver ι (atZero σ.toRingHom hs (finalFibre p q h) hz))
    (F : Layers V X) (he : ∀ x, ∃ n, x ∈ F.space n)
    (b : ℤ) (hr : j.range = ((Natural.levels F he).delay b).rees)
    (ha : ∀ a, F.act a = N.D (HC.direction Q a))
    (hst : ∀ g n x, x ∈ F.space n → N.K g x ∈ F.space n) :
    let W := atZero σ.toRingHom hs (finalFibre p q h) hz
    letI := Module.compHom W (ambient ι)
    ∃ (hg : Good F N.K) (e : W ≃ₗ[Poly V] F.Gr),
      (∀ x, e (axisProjection σ hs p q h hz x) = readSymbol F he b j hr x) ∧
      ∀ g w, e (move u W g w) = hg.graded g (e w) := by
  let W := atZero σ.toRingHom hs (finalFibre p q h) hz
  let c := Module.compHom W (algebraMap ℂ R)
  let a₀ := Module.compHom W (ambient ι)
  let tower : IsScalarTower ℂ (Poly V) W := complex_tower ι W
  let fin : Module.Finite (Poly V) W := axis_finite ι W hf
  refine @read_filtration V X (underlying (algebraMap ℂ A) (ModuleCat.of A M)) _ _ _ _ _ _
    F he b j hr G _ Q s _ N ha hst W _ c a₀ tower fin
    (axisProjection σ hs p q h hz) (axis_projection_onto σ hs p q h hz)
    (axis_projection_zero σ hs p q h hz j hp hq hc) ?_ (move u W) ?_
  · intro a x
    refine ⟨Module.toAddMonoidEnd A M (D (HC.direction Q a)) x,axis_coordinate σ hs p q h hz D ι hi a x,?_⟩
    intro i
    rw [ha]
    exact hd _ x i
  · intro g x
    exact ⟨Module.toAddMonoidEnd A M (v g : A) x,axis_compact σ hs p q h hz v u hu g x,hk g x⟩

end BMSZ.AC.Rees
