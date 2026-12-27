import CombUnipotent.Analysis.IntegralPolarConjugates
import CombUnipotent.Analysis.IntegralPolarDiagonal

/-! # Complete reducibility on the joint stabilizer, without a compact-form assumption on it -/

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

open Regular
variable {d : Compatible s v} {l : (ι → ℂ) → G}

omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem stabilizer_projectable (m : PolynomialActions s t β a b)
    (c : Polarized P Q xs α β) (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x) :
    Projectable.{w} s (s.stabilizer (β z)).subtype := by
  choose q hq _ using m.source
  let r := fun g ↦ q g z
  have he (g) : howeAction (1,s.rep g⁻¹) (β z) = β (r g) := (hq g z).symm
  have hr : MatrixMap s r := by
    obtain ⟨l,hl⟩ := β.exists_leftInverse_of_injective c.injective
    let R := l.comp ((LinearMap.llcomp ℂ W V V).flip (β z))
    have h (g) : R (s.rep g⁻¹).toLinearMap = r g := by
      change l (howeAction (1,s.rep g⁻¹) (β z)) = r g
      rw [he]
      exact DFunLike.congr_fun hl _
    simpa only [h] using (MatrixMap.matrix s).inv.post R
  have hm (g) : r g ∈ points P Q xs β x := c.orbit_mem hx hz (he g)
  have hc (l : s.stabilizer (β z)) (g : G) : r (l.val*g) = r g := by
    apply LinearMap.ker_eq_bot.mp c.injective
    rw [← he,← he,mul_inv_rev,map_mul]
    ext u
    change s.rep g⁻¹ (s.rep l.val⁻¹ (β z u)) = s.rep g⁻¹ (β z u)
    exact congrArg (s.rep g⁻¹) ((l⁻¹).prop u)
  intro E _ _ _ D hd U hu
  obtain ⟨F,hF,h⟩ := (Ideal.eq_top_iff_one _).mp (c.retractions_top hx hz hd hu)
  have hf := MatrixMap.compose r (fun i ↦ hr.post (LinearMap.proj i)) hF
  refine ⟨fun g ↦ conjugation D g (F (r g)),hd.conjugate hf,fun g ↦ ?_,?_⟩
  · obtain ⟨hs,hi⟩ := h (r g) (hm g) g (he g)
    exact ⟨hs,fun v hv ↦ by rw [hi v hv,map_one,one_smul]⟩
  intro l g
  simp only [Subgroup.subtype_apply,hc,conjugation_mul]

omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem joint_reductive (m : PolynomialActions s t β a b)
    (c : Polarized P Q xs α β) (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x)
    (ha : d.Algebraic) : Reductive (d.joint t (β z)) := by
  let N := multiple M (point (P.momentRight Q (β z))).asIdeal
  have hd : OrbitFibre.Algebraic s d.twist := ha
  apply Projectable.reductive (stabilizer_projectable m c hx hz) hd
    (N.mkQ.restrictScalars ℂ) N.mkQ_surjective
  intro l y
  change N.mkQ (d.twist l.val y) = d.joint t (β z) l (N.mkQ y)
  rw [d.twist_apply,LinearMap.map_smul_of_tower]
  rfl

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
