import CombUnipotent.AC.ReesLaurentLocalized
import CombUnipotent.AC.ReesSymbolComparison
import CombUnipotent.AC.ReesNilpotentComparison

/-! # The cycle of the prescribed module on every containing orbit closure
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit
open scoped Classical Fibres
open BMSZ.Orbit.Levi
open Homogeneous hiding Poly
open Analysis.SectionTen.HarishChandra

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
theorem recognized_axis (hK : ClassicalCover s) (Y : ModuleCat.{0} R)
    (hcov : ∀ g z, ι (Affine.action s g z) = (u g : R) * ι z * (↑(u g)⁻¹ : R))
    (hl : ∀ z : ℤ → X, (Function.support z).Finite →
      ∃ (n : ℕ) (x : M), ∀ i : ℤ, j x i = z (i-n))
    (hsum : ∀ x : M, (Function.support (j x)).Finite)
    (hg : ∀ x : M, ∀ i : ℤ, (fun n : ℤ ↦ if n = i then j x i else 0) ∈ j.range)
    (hw : withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V))
      (atZero σ.toRingHom hs (finalFibre p q h) hz))
    (hy : withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V)) Y)
    (he : points ι (atZero σ.toRingHom hs (finalFibre p q h) hz) = points ι Y)
    (hclass : let W := atZero σ.toRingHom hs (finalFibre p q h) hz
      sameClass.{0} (withinSet ι (rationalDomain s u) (points ι W)) W Y) :
    let W := atZero σ.toRingHom hs (finalFibre p q h) hz
    Nonempty (HC.Filtration N) ∧
      ∀ xs : DualPart, symbolSupport ι W ⊆ shapeClosure Q xs →
        ∃ (z : KGroup s xs) (z' : KGroup (dualCover s) xs),
          realizes s ι u xs W z ∧ realizes s ι u xs Y z ∧
          realizes (dualCover s) ι u xs W z' ∧ realizes (dualCover s) ι u xs Y z' ∧
          (∀ T : HC.Filtration N, (∃ m, power T.levels.Gr (output Q xs) m = ⊥) ∧
            (Mixed.classes s xs).valid T.good.graded ∧
            (Mixed.classes (dualCover s) xs).valid T.good.graded ∧
            (Mixed.classes s xs).value T.good.graded = z ∧
            (Mixed.classes (dualCover s) xs).value T.good.graded = z' ∧
            Bundles.cycle hK xs T.good.graded = Bundles.extend hK xs z ∧
            T.targetCycle hK xs = Bundles.extend (dual_classical hK) xs z') := by
  let W := atZero σ.toRingHom hs (finalFibre p q h) hz
  have hf := ((onSet_iff ι).mp hw.2).1
  have hf' := ((onSet_iff ι).mp hy.2).1
  have hr := laurent_localized σ hs p q h hz j hp hq hc N D v ι u hi hu hd hk a b pa qb
    hf hl hsum hg
  refine ⟨?_,fun xs hxs ↦ symbol_comparison s ι u xs W Y hcov N hK hf hf' hw.1 hy.1 he
    hclass hxs hr⟩
  obtain ⟨F,_⟩ := hr
  exact ⟨F⟩

end BMSZ.AC.Rees
