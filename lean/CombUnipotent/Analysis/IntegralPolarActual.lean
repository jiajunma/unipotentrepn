import CombUnipotent.Analysis.IntegralPolarInduction

/-! # Lemma 8.14 and both reductivity inputs on a regular joint fibre -/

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

omit [FiniteDimensional ℂ W] in
theorem diagonal_algebraic (m : PolynomialActions s t β a b)
    (hβ : LinearMap.ker β = ⊥) (ha : d.Algebraic) (hp : PureAction a v x ρ) :
    OrbitFibre.Algebraic s ρ := by
  intro w
  obtain ⟨r,rfl⟩ := (multiple _ _).mkQ_surjective w
  induction r using TensorProduct.inductionOn with
  | add _ _ hi hj => simp only [map_add]; exact hi.add hj
  | tmul p y =>
    obtain ⟨F,hF,hf⟩ := m.polynomial hβ p
    obtain ⟨J,hJ,hj⟩ := ha y
    refine ⟨_,Expression.pair (purePair (Poly V) M x) hF hJ,fun g ↦ ?_⟩
    change purePair (Poly V) M x _ _ = ρ g _
    rw [hp g,hf,hj,d.twist_apply,← purePair_apply,map_smul,map_smul,LinearMap.smul_apply]

variable [Module.Finite (Poly V) M]

def inductionEquiv (m : PolynomialActions s t β a b)
    (c : Polarized P Q xs α β) (ha : d.Algebraic) (hp : PureAction a v x ρ)
    (hi : input Q xs ≤ Module.annihilator (Poly V) M)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x) :
    tensorFibre x (Poly V) (MvPolynomial ι ℂ) M ≃ₗ[ℂ]
      induced s (s.stabilizer (β z)).subtype (d.joint t (β z)) :=
  algebraicInduction (c.sections m ha hp hi hx hz) rfl (diagonal_algebraic m c.injective ha hp)

theorem inductionEquiv_apply (m : PolynomialActions s t β a b)
    (c : Polarized P Q xs α β) (ha : d.Algebraic) (hp : PureAction a v x ρ)
    (hi : input Q xs ≤ Module.annihilator (Poly V) M)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x) (w g) :
    (inductionEquiv m c ha hp hi hx hz w).val g = (c.above hz).evaluate (ρ g w) := rfl

def lemma_8_14 (m : PolynomialActions s t β a b)
    (c : Polarized P Q xs α β) (ha : d.Algebraic) (hp : PureAction a v x ρ)
    (hi : input Q xs ≤ Module.annihilator (Poly V) M)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x) :
    fixed ρ ≃ₗ[ℂ] fixed (d.joint t (β z)) :=
  (c.sections m ha hp hi hx hz).evaluateEquiv

def actual (m : PolynomialActions s t β a b)
    (c : Polarized P Q xs α β) (ha : d.Algebraic) (hp : PureAction a v x ρ)
    (hi : input Q xs ≤ Module.annihilator (Poly V) M)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x) :
    Transitive a v (c.above hz) ρ (d.joint t (β z)) :=
  c.transitive m ha hp hi hx hz (diagonal_algebraic m c.injective ha hp).reductive
    (joint_reductive m c hx hz ha)

def pointEquiv (m : PolynomialActions s t β a b)
    (c : Polarized P Q xs α β) (ha : d.Algebraic)
    (hi : input Q xs ≤ Module.annihilator (Poly V) M)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x) :
    Fibre (Theta (Poly V) (Poly W) a v) x ≃ₗ[ℂ]
      Fibre M (P.momentRight Q (β z)) ⧸ moving (d.joint t (β z)) :=
  (actual m c ha (m.action_exists (c := c) (d := d) x).choose_spec hi hx hz).fibreEquiv

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
