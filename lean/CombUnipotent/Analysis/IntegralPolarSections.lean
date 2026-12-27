import CombUnipotent.Analysis.IntegralPolarLifts
import CombUnipotent.Analysis.IntegralGoodRank

/-! # Algebraic sections over the regular polarized joint fibre -/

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

variable {U : G → Fibre M (P.momentRight Q (β z))}

omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem orbit_mem (c : Polarized P Q xs α β) (hx : HasColumns x xs)
    (hz : z ∈ points P Q xs β x)
    {y : ι → ℂ} (h : howeAction (1,s.rep g) (β z) = β y) : y ∈ points P Q xs β x := by
  have he : P.momentLeft Q (β y) = x := by
    rw [← h,P.momentLeft_howeAction Q P.isometryGroup.one_mem (s.compact g).1]
    exact hz.1
  refine ⟨he,MomentTangent.source_columns (he.symm ▸ hx) ?_ c.regular⟩
  rw [← h,P.momentRight_howeAction Q P.isometryGroup.one_mem (s.compact g).1]
  exact Below.conj _ (fun n ↦ (hz.2 n).le)

theorem realize [FiniteDimensional ℂ (Fibre M (P.momentRight Q (β z)))]
    (c : Polarized P Q xs α β) (m : PolynomialActions s t β a b) (ha : d.Algebraic)
    (hp : PureAction a v x ρ)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x)
    (hu : ∀ e : Dual ℂ (Fibre M (P.momentRight Q (β z))), (fun g ↦ e (U g)) ∈ matrixPolynomials s)
    (hv : ∀ (r : s.stabilizer (β z)) g, U (r.val*g) = d.joint t (β z) r (U g)) :
    ∃ w, ∀ g, (c.above hz).evaluate (ρ g w) = U g := by
  obtain ⟨F,hF,h⟩ := (Ideal.eq_top_iff_one _).mp (c.lifts_top ha hx hz hu hv)
  obtain ⟨w,hw⟩ := hF.presents (purePair (Poly V) M x)
  refine ⟨w,fun g ↦ ?_⟩
  obtain ⟨q,hq,_⟩ := m.source g
  have he := (hq z).symm
  rw [c.evaluate_translated m d hp hz hw he,h _ (c.orbit_mem hx hz he) g he,map_one,one_smul]

def sections [Module.Finite (Poly V) M]
    (c : Polarized P Q xs α β) (m : PolynomialActions s t β a b) (ha : d.Algebraic)
    (hp : PureAction a v x ρ)
    (hi : input Q xs ≤ Module.annihilator (Poly V) M)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x) :
    Sections ρ (d.joint t (β z)) (c.above hz).evaluate where
  incl := (s.stabilizer (β z)).subtype
  regular := matrixPolynomials s
  constants := matrixConstants s
  covariant := m.covariant d c hz hp
  faithful := by
    intro u w h
    apply sub_eq_zero.mp
    apply c.separates m ha hp hi hx hz
    intro g
    rw [map_sub,map_sub,h g,sub_self]
  induced := by
    let := finite_fibre M (P.momentRight Q (β z))
    exact fun _ hu hv ↦ c.realize m ha hp hx hz hu hv

def transitive [Module.Finite (Poly V) M]
    (c : Polarized P Q xs α β) (m : PolynomialActions s t β a b) (ha : d.Algebraic)
    (hp : PureAction a v x ρ)
    (hi : input Q xs ≤ Module.annihilator (Poly V) M)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x)
    (hl : Reductive ρ) (hr : Reductive (d.joint t (β z))) :
    Transitive a v (c.above hz) ρ (d.joint t (β z)) :=
  ⟨hp,c.sections m ha hp hi hx hz,hl,hr⟩

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
