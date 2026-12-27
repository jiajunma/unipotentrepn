import CombUnipotent.Analysis.IntegralPolarFormula

/-! # Proposition 8.16 as an explicit finite stabilizer sum on the source layers -/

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

variable {m : PolynomialActions s t β a b}
  {C : Type*} [AddCommGroup C] [PartialOrder C]
  {E : Associated.{u} (Poly W) H C} {R : OrbitTable.{u,w} t xs C}

variable [IsOrderedAddMonoid C] {r : ℕ}

def OrbitTable.upper (R : OrbitTable.{u,w} t xs C) (m : PolynomialActions s t β a b)
    (c : Polarized P Q xs α β) (d : Compatible s v) (r : ℕ) : C :=
  ∑ n ∈ Finset.range r, R.lift m c (d.layer (preserves d xs) n)

variable [IsNoetherian (Poly V) M]

theorem lift_layer (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (ha : d.Algebraic) (e : R.Formula E) (n : ℕ) :
    E.valid (b.action ((preserves d xs).action n)) ∧
      E.value (b.action ((preserves d xs).action n)) = R.lift m c (d.layer (preserves d xs) n) := by
  have : Module.Finite (Poly V) (power M (input Q xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact proposition_8_12 m c (ha.layer _ _) e (layer_killed _ _ _)

theorem proposition_8_16 (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (ha : d.Algebraic) (e : R.Formula E) (hr : power M (input Q xs) r = ⊥) :
    Module.Finite (Poly W) (Theta (Poly V) (Poly W) a v) ∧
    (∃ n, power (Theta (Poly V) (Poly W) a v) (output P xs) n = ⊥) ∧
    E.valid (b.action v) ∧ E.value (b.action v) ≤ R.upper m c d r := by
  have ht := admissible m c ha e hr
  refine ⟨m.target_finite (c := c) ha,c.target_bound hr,ht,?_⟩
  let p := (diagonal (Poly V) (Poly W) a v).mkQ
  have w : ThetaQuotient a v p := ThetaQuotient.identity
  have he : b.Pairs p (b.action v) := b.action_tmul v
  let I := input Q xs
  rw [Associated.filtration ht (Image.part p I) (he.stable I)
    (Image.step p I) (Image.start p I w.onto) r (Image.finish p I r hr)]
  apply Finset.sum_le_sum
  intro n _
  obtain ⟨hv,hv'⟩ := lift_layer m c ha e n
  rw [← hv']
  exact (Associated.of_surjection hv (w.project (preserves d xs) n)
    (w.project_onto (preserves d xs) n)
    (TargetMove.project_equivariant he w (preserves d xs) n)).2

theorem quotient_upper {N : Type u} [AddCommGroup N] [Module (Poly W) N]
    {τ : H → N →+ N}
    (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (ha : d.Algebraic) (e : R.Formula E) (hr : power M (input Q xs) r = ⊥)
    (f : Theta (Poly V) (Poly W) a v →ₗ[Poly W] N)
    (hf : Function.Surjective f) (he : ∀ k x, f (b.action v k x) = τ k (f x)) :
    Module.Finite (Poly W) N ∧ (∃ n, power N (output P xs) n = ⊥) ∧
      E.valid τ ∧ E.value τ ≤ R.upper m c d r := by
  obtain ⟨hf',_,hv,hh⟩ := proposition_8_16 m c ha e hr
  obtain ⟨hτ,hτ'⟩ := Associated.of_surjection hv f hf he
  obtain ⟨l,hl⟩ := Transport.of_radical c.radical (Ideal.fg_of_isNoetherianRing _)
  exact ⟨Module.Finite.of_surjective f hf,⟨l*r,Image.bounded _ hl (ThetaQuotient.of_map hf).onto hr⟩,
    hτ,hτ'.trans hh⟩

variable {B : Type*} [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B]
  {D : Associated.{u} (Poly V) G B} {θ : B →+ C}

omit [IsNoetherian (Poly V) M] [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  [PartialOrder C] [IsOrderedAddMonoid C] [IsOrderedAddMonoid B] in
theorem upper_eq (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (R : OrbitTable.{u,w} t xs C) (d : Compatible s v) (hr : power M (input Q xs) r = ⊥)
    (hv : D.valid v)
    (h : ∀ n < r, R.lift m c (d.layer (preserves d xs) n) =
      θ (D.value ((preserves d xs).action n))) :
    R.upper m c d r = θ (D.value v) := by
  rw [Associated.powers hv (preserves d xs) r hr,map_sum]
  exact Finset.sum_congr rfl fun n hn ↦ h n (Finset.mem_range.mp hn)

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
