import CombUnipotent.Analysis.IntegralFockPlain

/-! # Real compact averaging from algebraic actions on complex covers -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

variable {V W G H ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H a}
  (U : PolynomialActions s t β a b)



variable {M : Type*} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {u : G → M →+ M} (d : Compatible s u)

def underlying (U : PolynomialActions s t β a b) : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ :=
  fun g ↦ U.plain g

def twisted (d : Compatible s u) : G → M →+ M :=
  fun g ↦ (d.twist g).toAddMonoidHom

variable [TopologicalSpace Q.compactGroup]
  (hc : ∀ φ : Coordinate V, Continuous fun k : Q.compactGroup ↦ φ k.val.toLinearMap)
  (l : Q.compactGroup → G) (hl : ∀ k, s.rep (l k) = k.val)

omit [Module (Poly V) M] [IsScalarTower ℂ (Poly V) M] in
def from_matrix (hc : ∀ φ : Coordinate V, Continuous fun k : Q.compactGroup ↦ φ k.val.toLinearMap)
    (l : Q.compactGroup → G) (hl : ∀ k, s.rep (l k) = k.val)
    (m : G → Module.End ℂ M)
    (hm : ∀ g h x, m (g*h) x = m g (m h x))
    (hp : ∀ x, ∃ F, Expression F ∧ ∀ g, F (Infinitesimal.point (s.rep g).toLinearMap) = m g x) :
    Fock.Motion Q.compactGroup M where
  op k := m (l k)
  mul g h x := by
    obtain ⟨F,_,he⟩ := hp x
    rw [← hm,← he,← he,map_mul,hl,hl,hl]
    rfl
  finite x := by
    obtain ⟨F,hF,he⟩ := hp x
    have hf := hF.continuous_orbit (x := fun k : Q.compactGroup ↦ Infinitesimal.point k.val.toLinearMap) hc
    simpa only [← he,hl] using hf

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]

def averaging (U : PolynomialActions s t β a b) (d : Compatible s u)
    (hc : ∀ φ : Coordinate V, Continuous fun k : Q.compactGroup ↦ φ k.val.toLinearMap)
    (l : Q.compactGroup → G) (hl : ∀ k, s.rep (l k) = k.val)
    (ha : d.Algebraic) (hi : LinearMap.ker β = ⊥) (adj : ∀ z, α z = P.bilAdjoint Q (β z))
    (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β) :
    Fock.Covariant Q.compactGroup V U.underlying (twisted d) where
  incl := l
  ring := {
    __ := from_matrix hc l hl U.plain (U.plain_mul hi) (U.plain_polynomial hi)
    product k p q := U.plain_prod _ _ _
    degree k := U.plain_degree _ }
  twist := from_matrix hc l hl U.plain (U.plain_mul hi) (U.plain_polynomial hi)
  base := from_matrix hc l hl d.twist (by intro g h x; rw [map_mul]; rfl) ha
  first _ _ := rfl
  last _ _ := rfl
  compatible k r := by
    refine ⟨_,fun p ↦ ?_,d.twist_semi (l k) r⟩
    change U.plain (l k) (r • p) = _ • U.plain (l k) p
    rw [plain_apply,U.semi adj hα,plain_apply,smul_comm]
  semi k p q := U.plain_prod _ _ _

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
