import CombUnipotent.Analysis.IntegralPolarLocal

/-! # Rational local sections of the joint orbit map -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

universe u g w
variable {G H : Type*} [Group G] [Group H] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ι : Type u} [Fintype ι]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {b : TargetMove (Poly V) (Poly W) H a}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}


variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {xs : DualPart}

variable {s : Cover G Q} {t : Cover H P} {x : Module.End ℂ W} {z : ι → ℂ}
  {g : G} {k : H} {c : Polarized P Q xs α β}

open Regular PolarOrbit.Reflect

omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem local_section (c : Polarized P Q xs α β) (s : Cover G Q)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x) {w : ι → ℂ}
    (hw : w ∈ points P Q xs β x) :
    ∃ k : (ι → ℂ) → G, (∀ y ∈ points P Q xs β x, howeAction (1,s.rep (k y)) (β z) = β y) ∧
      Local (points P Q xs β x) w (fun y ↦ (s.rep (k y)).toLinearMap) := by
  let Z := points P Q xs β x
  obtain ⟨g,hg⟩ := c.one_orbit s hx hz hw
  obtain ⟨u,hu⟩ := MomentTangent.inner_inverse (P.momentLeft Q (β w))
  let d := fun y ↦ LinearMap.det (pivot P Q u (β w) (β y))
  let N := fun y ↦ numerator P Q u (β w) (β y)
  have hN : Expression N := numerator_regular (Expression.linear β)
  have hD : Scalar d := (pivot_regular (Expression.linear β)).det
  have hk (y) (hy : y ∈ Z) : LinearMap.ker (β y) = LinearMap.ker (P.momentLeft Q (β y)) :=
    full_image c.dual c.regular (show HasColumns (P.momentLeft Q (β y)) xs from hy.1.symm ▸ hx)
      (fun n ↦ (hy.2 n).le)
  have h (y) : ∃ l : G, y ∈ Z → howeAction (1,s.rep l) (β z) = β y ∧
      (d y ≠ 0 → (s.rep l).toLinearMap = (d y)⁻¹ • (N y).comp (s.rep g).toLinearMap) := by
    by_cases hy : y ∈ Z
    · by_cases hd : d y ≠ 0
      · have hr : Valid P Q u (β w) (β y) :=
          ⟨hu,hk w hw,hk y hy,hw.1.trans hy.1.symm,hd⟩
        obtain ⟨i,hi,he,ht⟩ := hr.isometry c.dual (c.polarized w) (c.polarized y)
        obtain ⟨r,rfl⟩ := s.onto i hi
        refine ⟨r*g,fun _ ↦ ⟨?_,fun _ ↦ ?_⟩⟩
        · ext v
          rw [map_mul]
          change s.rep r (s.rep g (β z v)) = β y v
          rw [show s.rep g (β z v) = β w v from DFunLike.congr_fun hg v,ht]
        rw [map_mul]
        change (s.rep r).toLinearMap.comp (s.rep g).toLinearMap = _
        rw [he]
        rfl
      obtain ⟨l,hl⟩ := c.one_orbit s hx hz hy
      exact ⟨l,fun _ ↦ ⟨hl,fun he ↦ absurd he hd⟩⟩
    exact ⟨1,fun he ↦ absurd he hy⟩
  choose k hh using h
  obtain ⟨p,hp⟩ := hD
  have hne : eval w p ≠ 0 := by rw [hp]; exact center hu
  refine ⟨k,fun y hy ↦ (hh y hy).1,p^2,by rw [map_pow]; exact pow_ne_zero _ hne,_,
    Expression.smul (show Scalar d from ⟨p,hp⟩) (hN.comp (Expression.constant (s.rep g).toLinearMap)),?_⟩
  intro y hy
  rw [map_pow,hp]
  by_cases hd : d y = 0
  · rw [hd,zero_smul,zero_pow (by decide),zero_smul]
  dsimp only
  rw [(hh y hy).2 hd,pow_two,mul_smul,smul_inv_smul₀ hd]

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
