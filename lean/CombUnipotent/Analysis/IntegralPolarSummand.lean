import CombUnipotent.Analysis.IntegralPolarTarget

/-! # The geometric summand from the source stabilizer and its equality with a target fibre -/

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

variable {K C : Type*} [AddCommGroup C] {i : K → H} {m : PolynomialActions s t β a b}

def matched (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (d : Compatible s v) (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x)
    (hi : ∀ j, (t.rep (i j)).conj x = x) (j : K) :
    Partner b v (aeval (R := ℂ) z).toLinearMap (d.joint t (β z)) (i j) :=
  m.partner c d (c.partner_exists s hx hz (hi j)).choose_spec

def geometric (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (d : Compatible s v) (hx : HasColumns x xs) (hi : ∀ j, (t.rep (i j)).conj x = x)
    (ω : ClassOf.{u} K C) : C :=
  if h : (points P Q xs β x).Nonempty then
    ω.value fun j w ↦ (matched m c d hx h.choose_spec hi j).descended w
  else 0

variable [Module.Finite (Poly V) M]

theorem geometric_term (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (ha : d.Algebraic) (hI : input Q xs ≤ Module.annihilator (Poly V) M)
    (hx : HasColumns x xs) (hi : ∀ j, (t.rep (i j)).conj x = x)
    (ω : ClassOf.{u} K C) :
    Contribution.{u,g} c b v x i ω (geometric m c d hx hi ω) := by
  unfold geometric
  split
  next h =>
    have hp := (m.action_exists (c := c) (d := d) x).choose_spec
    exact .over h.choose_spec (actual m c ha hp hI hx h.choose_spec)
      (matched m c d hx h.choose_spec hi)
  next h => exact .empty (Set.not_nonempty_iff_eq_empty.mp h)

theorem fibre_class (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (ha : d.Algebraic) (hI : input Q xs ≤ Module.annihilator (Poly V) M)
    (hx : HasColumns x xs) (hi : ∀ j, (t.rep (i j)).conj x = x)
    (ω : ClassOf.{u} K C) :
    ω.value ((m.fixes c hi).target v) = geometric m c d hx hi ω :=
  ((geometric_term m c ha hI hx hi ω).term hx).compute hI (m.fixes c hi)

theorem point_intertwines (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (ha : d.Algebraic) (hI : input Q xs ≤ Module.annihilator (Poly V) M)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x)
    (hi : ∀ j, (t.rep (i j)).conj x = x) (j : K)
    (r : Partner b v (aeval (R := ℂ) z).toLinearMap (d.joint t (β z)) (i j))
    (w : Fibre (Theta (Poly V) (Poly W) a v) x) :
    pointEquiv m c ha hI hx hz ((m.fixes c hi).target v j w) =
      r.descended (pointEquiv m c ha hI hx hz w) :=
  Partner.intertwines (actual m c ha
    (m.action_exists (c := c) (d := d) x).choose_spec hI hx hz) (m.fixes c hi) j r w

theorem geometric_eq (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (ha : d.Algebraic) (hI : input Q xs ≤ Module.annihilator (Poly V) M)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x)
    (hi : ∀ j, (t.rep (i j)).conj x = x)
    (r : ∀ j, Partner b v (aeval (R := ℂ) z).toLinearMap (d.joint t (β z)) (i j))
    (ω : ClassOf.{u} K C) :
    geometric m c d hx hi ω = ω.value fun j w ↦ (r j).descended w := by
  rw [← fibre_class m c ha hI hx hi ω]
  exact ω.equiv (pointEquiv m c ha hI hx hz)
    (fun j ↦ point_intertwines m c ha hI hx hz hi j (r j))

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
