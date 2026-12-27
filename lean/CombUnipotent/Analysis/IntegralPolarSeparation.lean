import CombUnipotent.Analysis.IntegralPolarKernel

/-! # Evaluation after transport along the source orbit separates all sections -/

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

variable {ρ : G →* Module.End ℂ (tensorFibre x (Poly V) (MvPolynomial ι ℂ) M)}
  {w : tensorFibre x (Poly V) (MvPolynomial ι ℂ) M} {F : (ι → ℂ) → M}
  {m : PolynomialActions s t β a b}

omit [FiniteDimensional ℂ V] in
theorem evaluate_translated (c : Polarized P Q xs α β)
    (m : PolynomialActions s t β a b) (d : Compatible s v)
    (hp : PureAction a v x ρ) (hz : z ∈ points P Q xs β x)
    (hF : Presents (purePair (Poly V) M x) F w)
    {y : ι → ℂ} (h : howeAction (1,s.rep g⁻¹) (β z) = β y) :
    (c.above hz).evaluate (ρ g w) =
      (multiple M (point (P.momentRight Q (β z))).asIdeal).mkQ (d.twist g (F y)) := by
  induction hF with
  | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
  | pure p r =>
    obtain ⟨q,hq,hg⟩ := m.source g
    have he : q z = y := LinearMap.ker_eq_bot.mp c.injective ((hq z).trans h)
    rw [purePair_apply,hp g,Above.evaluate_mk,AlgHom.toLinearMap_apply,aeval_eq_eval,hg,he,
      map_smul,d.twist_apply,LinearMap.map_smul_of_tower,LinearMap.map_smul_of_tower,mul_smul,
      smul_comm]

theorem relation_at (c : Polarized P Q xs α β) (m : PolynomialActions s t β a b)
    (ha : d.Algebraic) (hp : PureAction a v x ρ)
    (hi : input Q xs ≤ Module.annihilator (Poly V) M)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x)
    (hF : Presents (purePair (Poly V) M x) F w)
    (hw : ∀ g, (c.above hz).evaluate (ρ g w) = 0)
    (y : ι → ℂ) (hy : y ∈ points P Q xs β x) :
    Relation (purePair (Poly V) M x) (points P Q xs β x) y F := by
  obtain ⟨l,hl,hL⟩ := c.local_section s hx hz hy
  let N := (multiple M (point (P.momentRight Q (β z))).asIdeal).restrictScalars ℂ
  have hn (r) (hr : r ∈ points P Q xs β x) : d.twist (l r)⁻¹ (F r) ∈ N := by
    apply (Submodule.Quotient.mk_eq_zero (multiple M _)).mp
    exact (c.evaluate_translated m d hp hz hF (g := (l r)⁻¹)
      (by rw [inv_inv]; exact hl r hr)).symm.trans (hw _)
  have ht := variable_kernel purePair_balanced (fun r ↦ d.twist (l r)) N
    (c.local_kernel ha hi hL hl) (ha.local_apply hL.inverse hF.expression) hn
  apply ht.congr
  intro r _
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
  rfl

theorem separates (c : Polarized P Q xs α β) (m : PolynomialActions s t β a b)
    (ha : d.Algebraic) (hp : PureAction a v x ρ)
    (hi : input Q xs ≤ Module.annihilator (Poly V) M)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x)
    (hw : ∀ g, (c.above hz).evaluate (ρ g w) = 0) : w = 0 := by
  obtain ⟨F,hF⟩ := presents_all w
  obtain ⟨G,hG,h⟩ := Relation.glue (Infinitesimal.joint_locus c.dual c.onto c.adj c.regular hx)
    purePair_balanced (c.relation_at m ha hp hi hx hz hF hw)
  apply hF.unique hG (Z := points P Q xs β x) _ (fun y hy ↦ (h y hy).symm)
  intro p hq u
  apply purePair_vanish hi
  rw [c.source_map,c.target_map]
  exact (Infinitesimal.joint_ideal c.dual c.onto c.injective c.adj c.regular hx).le hq

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
