import CombUnipotent.Analysis.IntegralPolarGeometry

/-! # Covariance of the two evaluations and the induced geometric contribution -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

universe u g w
variable {G : Type g} {H : Type*} [Group G] [Group H] {V W : Type*} [AddCommGroup V] [Module ℂ V]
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

variable {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {v : G → M →+ M}

namespace PolynomialActions

variable (m : PolynomialActions s t β a b) (d : Compatible s v)
  {ρ : G →* Module.End ℂ (tensorFibre x (Poly V) (MvPolynomial ι ℂ) M)}

omit [FiniteDimensional ℂ V] in
omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
def partner (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (d : Compatible s v) (h : s.Matches t (β z) g k) :
    Partner b v (aeval (R := ℂ) z).toLinearMap (d.joint t (β z)) k :=
  d.partner h (by
    intro p
    rw [AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,aeval_eq_eval]
    exact m.pointwise c h p)

include m in
omit [FiniteDimensional ℂ V] in
theorem covariant (d : Compatible s v) (c : Polarized P Q xs α β)
    (hz : z ∈ points P Q xs β x) (hp : PureAction a v x ρ)
    (l : s.stabilizer (β z)) (w : tensorFibre x (Poly V) (MvPolynomial ι ℂ) M) :
    (c.above hz).evaluate (ρ l.val w) =
      d.joint t (β z) l ((c.above hz).evaluate w) := by
  obtain ⟨w,rfl⟩ := (multiple _ _).mkQ_surjective w
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul p y =>
    rw [hp _,Above.evaluate_mk,Above.evaluate_mk,map_smul,d.joint_mk,AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply,aeval_eq_eval,m.fixed c l.prop,mul_smul,smul_comm]

theorem contribution {K B : Type*} [AddCommGroup B]
    (m : PolynomialActions s t β a b) (d : Compatible s v) (c : Polarized P Q xs α β)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x)
    (tr : Transitive a v (c.above hz) ρ (d.joint t (β z)))
    {i : K → H} (hi : ∀ j, (t.rep (i j)).conj x = x) (ω : ClassOf.{u} K B) :
    ∃ r : ∀ j, Partner b v (aeval (R := ℂ) z).toLinearMap (d.joint t (β z)) (i j),
      Contribution.{u,g} c b v x i ω (ω.value fun j w ↦ (r j).descended w) := by
  choose g hg using fun j ↦ c.partner_exists s hx hz (hi j)
  let r := fun j ↦ m.partner c d (hg j)
  exact ⟨r,Contribution.over (ω := ω) (c := c) hz tr r⟩

end PolynomialActions

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
