import CombUnipotent.Analysis.IntegralPolarTable

/-! # The complete stabilizer sum in Proposition 8.12 -/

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

omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem radical (c : Polarized P Q xs α β) :
    (output P xs).map (algebraMap (Poly W) (MvPolynomial ι ℂ)) ≤
      ((input Q xs).map (algebraMap (Poly V) (MvPolynomial ι ℂ))).radical := by
  rw [c.source_map,c.target_map]
  apply regular_radical α β Q.p c.regular c.target
  intro y
  rw [c.adj]
  exact P.momentLeft_mem_p Q c.dual (β y) (c.polarized y)

omit [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M] [Group G] in
theorem target_bound (c : Polarized P Q xs α β) {r : ℕ}
    (hr : power M (input Q xs) r = ⊥) :
    ∃ n, power (Theta (Poly V) (Poly W) a v) (output P xs) n = ⊥ := by
  obtain ⟨l,hl⟩ := Transport.of_radical c.radical (Ideal.fg_of_isNoetherianRing _)
  exact ⟨l*r,Image.bounded _ hl (diagonal _ _ a v).mkQ_surjective hr⟩

omit [Module ℂ M] [IsScalarTower ℂ (Poly V) M] [Group G]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] in
theorem higher_zero (c : Polarized P Q xs α β)
    (hI : input Q xs ≤ Module.annihilator (Poly V) M) (hx : HasColumns x xs)
    (hp : x ∈ P.p) (n : ℕ) :
    Subsingleton (Fibre (Layer (Theta (Poly V) (Poly W) a v) (output P xs) (n+1)) x) := by
  obtain ⟨d,hd,h⟩ := c.reduced_at hx
  exact higher_fibre (diagonal (Poly V) (Poly W) a v).mkQ_surjective hI c.radical h hd
    (fun p he ↦ RingHom.mem_ker.mpr (he _ hp (fun j ↦ (hx j).le))) n

def OrbitTable.lift (R : OrbitTable.{u,w} t xs C) (m : PolynomialActions s t β a b)
    (c : Polarized P Q xs α β) (d : Compatible s v) : C :=
  ∑ j, geometric m c d (R.columns j) (R.fixes j) (R.weight j)

variable [Module.Finite (Poly V) M]

theorem admissible (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (ha : d.Algebraic) (e : R.Formula E) {r : ℕ} (hr : power M (input Q xs) r = ⊥) :
    E.valid (b.action v) := by
  have := m.target_finite (c := c) ha
  have : IsNoetherian (Poly W) (Theta (Poly V) (Poly W) a v) := theta_noetherian c.target_map
  exact e.coherent _ (m.target_algebraic (c := c) v) (c.target_bound hr)

variable [IsOrderedAddMonoid C]

theorem proposition_8_12 (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (ha : d.Algebraic) (e : R.Formula E)
    (hI : input Q xs ≤ Module.annihilator (Poly V) M) :
    E.valid (b.action v) ∧ E.value (b.action v) = R.lift m c d := by
  have := m.target_finite (c := c) ha
  have : IsNoetherian (Poly W) (Theta (Poly V) (Poly W) a v) := theta_noetherian c.target_map
  have h1 : power M (input Q xs) 1 = ⊥ := by
    rw [power,pow_one]
    apply eq_bot_iff.mpr
    exact Submodule.smul_le.mpr fun p hp y _ ↦ Module.mem_annihilator.mp (hI hp) y
  obtain ⟨n,hn⟩ := c.target_bound (a := a) (v := v) h1
  obtain ⟨hv,h⟩ := e.collapse (m.target_algebraic (c := c) v) hn
    (fun j i ↦ c.higher_zero hI (R.columns j) (R.in_slice j) i)
  refine ⟨hv,h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)⟩
  rw [← fibre_class m c ha hI (R.columns j) (R.fixes j) (R.weight j)]
  apply (R.weight j).equiv (LinearEquiv.refl ℂ _)
  intro l y
  obtain ⟨z,rfl⟩ := (multiple _ _).mkQ_surjective y
  rfl

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
