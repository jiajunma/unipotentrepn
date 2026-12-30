import CombUnipotent.AC.ReesGradedSpecialization
import CombUnipotent.AC.ReesRecognizedSupport
import CombUnipotent.AC.ReesFirstLimit

/-! # The closed limit and both stabilizer classes of the prescribed module
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.Orbit.Levi BMSZ.AC.Orbit Cycle Cayley.KS
open scoped Fibres
open Analysis.SectionTen.HarishChandra
open OrbitFibre
open scoped TensorProduct

open Homogeneous hiding Poly

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q)
variable {A M E : Type} [Ring A] [Algebra ℂ A] [AddCommGroup M]
    [Module A M] [AddCommGroup E] [Module ℂ E]
    (τ : Plane →ₐ[ℂ] A) (hc : ∀ r : Plane, ∀ z, Commute (τ r) z)
    (v : G →* Aˣ) (D : Q.g →ₗ[ℂ] A) (ρ : G →* End ℂ E)
    (j : underlying (algebraMap ℂ A) (ModuleCat.of A M) →ₗ[ℂ] Plane ⊗[ℂ] E)

include hc in
/-- The full support of every good filtration is the zero slice of
the closed punctured support. On each containing orbit closure the
two reductions realize the same classes for both conventions. -/
theorem cycle_limit
    (hK : ClassicalCover s)
    (hj : Function.Injective j)
    (hP : ∀ r : Plane, ∀ x : M, j (τ r • x : M) = r • j x)
    (hjv : ∀ g x, j (operators v (ModuleCat.of A M) g x) = (ρ g).lTensor Plane (j x))
    (hr : Rational s ρ) (ht : FiniteTypes ρ)
    (hl : ∀ x y, D x * D y - D y * D x = (τ (MvPolynomial.X 0)) * D (bracket x y))
    (he : ∀ g (x : Q.g),
      D ⟨(s.rep g).conj x.val,Q.conj_mem_g (s.compact g).1 x.prop⟩ * (v g : A) =
        (v g : A) * D x)
    (hk : ∀ c : Q.k, ∃ d : M → M,
      (∀ x, D ⟨c.val,(Q.mem_k.mp c.prop).1⟩ • x = (τ (MvPolynomial.X 0)) • d x) ∧
      ∀ x, d ((τ (MvPolynomial.X 1)) • x) = (τ (MvPolynomial.X 1)) • d x)
    [Module.Finite (lieAlgebraPart (τ (MvPolynomial.X 0)) (τ (MvPolynomial.X 1)) D) M]
    (hd : familyGrading (τ (MvPolynomial.X 0)) (τ (MvPolynomial.X 1)) D M)
    {X : Type} [AddCommGroup X] [Module ℂ X] (N : HC s X)
    (e : underlying (algebraMap ℂ A) (ModuleCat.of A M) →ₗ[ℂ] (ℤ → X))
    (ht' : ∀ x : M, ∀ i, e (τ (MvPolynomial.X 0) • x : M) i = e x (i-1))
    (hs' : ∀ x : M, e (τ (MvPolynomial.X 1) • x : M) = 0)
    (hker : ∀ x : M, e x = 0 →
      ∃ (n : ℕ) (y : M), τ (MvPolynomial.X 1) • y = τ (MvPolynomial.X 0) ^ n • x)
    (hD : ∀ a : Q.g, ∀ x : M, ∀ i, e (D a • x : M) i = N.D a (e x (i-1)))
    (hv : ∀ g : G, ∀ x : M, ∀ i, e ((v g : A) • x : M) i = N.K g (e x i))
    (hclear : ∀ z : ℤ → X, (Function.support z).Finite →
      ∃ (n : ℕ) (x : M), ∀ i : ℤ, e x i = z (i-n))
    (hfin : ∀ x : M, (Function.support (e x)).Finite)
    (hslice : ∀ x : M, ∀ i : ℤ, (fun n : ℤ ↦ if n = i then e x i else 0) ∈ e.range) :
    let S := actionPart τ D v
    ∃ (π : Plane →ₐ[ℂ] S) (F : Q.g →ₗ[ℂ] S) (r : G →* Sˣ)
      (hπ : ∀ z : Plane, ∀ x, Commute (π z) x),
      (∀ z, S.val (π z) = τ z) ∧ (∀ x, S.val (F x) = D x) ∧
      (∀ g, S.val (r g : S) = (v g : A)) ∧
      let p := planeAction π hπ M 0
      let q := planeAction π hπ M 1
      let h := plane_commute π hπ M 0 1
      let σ := jointMap p q ℂ
      let u := jointUnits r p q
      ∃ ι : Affine.RingOf Q →ₐ[ℂ] jointAlgebra p q,
        (∀ l, ι (Affine.coordinate Q l) = σ (F (HC.direction Q l))) ∧
        (∀ g r, ι (Affine.action s g r) =
          (u g : jointAlgebra p q) * ι r * (↑(u g)⁻¹ : jointAlgebra p q)) ∧
        Algebra.adjoin ℂ (Set.range ι ∪ Set.range fun g : G ↦ (u g : jointAlgebra p q)) = ⊤ ∧
        ∃ (hx : killed σ.toRingHom (finalFibre p q h)) (hy : killed σ.toRingHom (finalFibre q p h.symm)),
        let W := atZero σ.toRingHom (joint_onto p q (k := ℂ)) _ hx
        let Y := atZero σ.toRingHom (joint_onto p q (k := ℂ)) _ hy
        withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V)) W ∧
        withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V)) Y ∧
        points ι W = points ι Y ∧
        sameClass.{0} (withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V))) W Y ∧
        sameClass.{0} (withinSet ι (rationalDomain s u) (points ι W)) W Y ∧
        symbolSupport ι W = symbolSupport ι Y ∧
        (∀ T : HC.Filtration N, Symbols.support Q T.levels.Gr = symbolSupport ι W) ∧
        (let L := firstSpace q p h.symm ℂ
         let f := firstMap q p h.symm ℂ
         ∃ (μ : Affine.RingOf Q →ₐ[ℂ] firstAlgebra q p h.symm)
           (ν : Polynomial (Affine.RingOf Q) →ₐ[ℂ] firstAlgebra q p h.symm),
           (∀ l, μ (Affine.coordinate Q l) = f (F (HC.direction Q l))) ∧
           (∀ z, ν (Polynomial.C z) = μ z) ∧ ν Polynomial.X = f (π (MvPolynomial.X 1)) ∧
           finiteOver (k := ℂ) (B := Polynomial (Affine.RingOf Q)) ν L ∧
           ∀ x : Q.p, ∃ y : Polynomial (Affine.RingOf Q) →ₐ[ℂ] ℂ,
             (∀ g, y g = Affine.evaluate x (g.eval 0)) ∧ y Polynomial.X = 0 ∧
             ∀ T : HC.Filtration N, x.val ∈ Symbols.support Q T.levels.Gr ↔
               puncturedEquations (k := ℂ) (B := Affine.RingOf Q) ν L ≤ RingHom.ker y.toRingHom) ∧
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
  let S := actionPart τ D v
  obtain ⟨π,F,r,hπ,hp,hF,hr',ι,hi,hcov,hgen,hx,hy,hw,hY,hpt,hcone,hclass,heq,hcycles⟩ :=
    cycle_specialization s τ hc v D ρ j hK hj hP hjv hr ht hl he hk hd
      N e ht' hs' hker hD hv hclear hfin hslice
  haveI := inside_finite τ D π F hp hF M
  let p := planeAction π hπ M 0
  let q := planeAction π hπ M 1
  let e' : underlying (algebraMap ℂ S) (ModuleCat.of S M) →ₗ[ℂ] (ℤ → X) := e
  let h := plane_commute π hπ M 0 1
  let σ := jointMap p q ℂ
  let W := atZero σ.toRingHom (joint_onto p q (k := ℂ)) _ hx
  let Y := atZero σ.toRingHom (joint_onto p q (k := ℂ)) _ hy
  have hsup : ∀ T : HC.Filtration N, Symbols.support Q T.levels.Gr = symbolSupport ι W := by
    refine recognized_support (jointMap p q ℂ) (joint_onto p q (k := ℂ)) p q
      (plane_commute π hπ M 0 1) hx e' ?_ ?_ ?_ N F r ι (jointUnits r p q) hi (fun _ ↦ rfl)
      ?_ ?_ (π (MvPolynomial.X 0)) (π (MvPolynomial.X 1)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      hclear hfin hslice ((onSet_iff ι).mp hw.2).1
    · intro x
      change ∀ i, e (S.val (π (MvPolynomial.X 0)) • x : M) i = e x (i-1)
      rw [hp]
      exact ht' x
    · intro x
      change e (S.val (π (MvPolynomial.X 1)) • x : M) = 0
      rw [hp]
      exact hs' x
    · intro x h
      obtain ⟨n,y,hy'⟩ := hker x h
      refine ⟨n,y,?_⟩
      have hpow (m : ℕ) : (p ^ m) x = τ (MvPolynomial.X 0) ^ m • x := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ' p,pow_succ' (τ _),mul_smul]
          change S.val (π (MvPolynomial.X 0)) • (p ^ m) x = _
          rw [hp,ih]
      change S.val (π (MvPolynomial.X 1)) • y = (p ^ n) x
      rw [hp,hpow,hy']
    · intro a x
      change ∀ i, e (S.val (F a) • x : M) i = N.D a (e x (i-1))
      rw [hF]
      exact hD a x
    · intro g x
      change ∀ i, e (S.val (r g : S) • x : M) i = N.K g (e x i)
      rw [hr']
      exact hv g x
  refine ⟨π,F,r,hπ,hp,hF,hr',ι,hi,hcov,hgen,hx,hy,hw,hY,hpt,hcone,hclass,heq,hsup,?_,hcycles⟩
  have hbr (x y) : F x * F y - F y * F x = π (MvPolynomial.X 0) * F (bracket x y) := by
    apply (show Function.Injective S.val from Subtype.val_injective)
    rw [map_sub,map_mul,map_mul,map_mul,hF,hF,hp,hF]
    exact hl x y
  have hlow (c : Q.k) (x : M) : F ⟨c.val,(Q.mem_k.mp c.prop).1⟩ • x ∈ p.range := by
    obtain ⟨d,hc',_⟩ := hk c
    refine ⟨d x,?_⟩
    change S.val (π (MvPolynomial.X 0)) • d x = S.val (F _) • x
    rw [hp,hF]
    exact (hc' x).symm
  obtain ⟨μ,ν,hμ,hC,hX,hf,hlim⟩ :=
    first_limit p q h (π (MvPolynomial.X 0)) (π (MvPolynomial.X 1))
      (fun _ ↦ rfl) (fun _ ↦ rfl) F σ (joint_onto p q (k := ℂ)) hy ι hi hbr hlow
  refine ⟨μ,ν,hμ,hC,hX,hf,fun x ↦ ?_⟩
  obtain ⟨y,hy',h0,htest⟩ := hlim (Affine.evaluate x)
  refine ⟨y,hy',h0,fun T ↦ ?_⟩
  rw [hsup T,heq]
  exact (eval_mem_points ι Y ((onSet_iff ι).mp hY.2).1 x).symm.trans htest

end BMSZ.AC.Rees
