import CombUnipotent.Analysis.IntegralCycleReflectionPredecessor
import CombUnipotent.Analysis.IntegralCycleReflectionUpper
import CombUnipotent.Analysis.IntegralLeviThick

/-!
# The marked and weak geometric upper bounds from the smaller full class

The arguments in the two families use the same paired comparison, followed
by their respective arbitrary-dimensional orbit calculations.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta
open scoped Classical Fibres

universe u
variable {G V H W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C} {xs : DualPart}
  {η : G →* ℂ} {ν : H →* ℂ} {γ : RootType} {b : Kind}
  {ι : Type u} [Fintype ι]
  [Algebra (Poly W) (MvPolynomial ι ℂ)] [Algebra (Poly V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly W) (Poly V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly W) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)]
  {aa : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {bb : TargetMove (Poly W) (Poly V) H aa}
  {α : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)} {β : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
  (U : PolynomialActions s t β aa bb) (c : Polarized C D xs α β)
  (A : Indexed s (source D xs)) (J : Indexed (dualCover t) (orbitRanks C xs))
  {K L : Type*} {ρ : K → G} {σ : L → H} (hρ : Covers s ρ) (hσ : Covers (dualCover t) σ)
  {M : Type u} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] [IsNoetherian (Poly W) M] {v : G → M →+ M}
  {d : Polarized.Compatible s v} {r : ℕ} (ha : d.Algebraic) (hm : power M (input D xs) r = ⊥)

def Prediction (d : Polarized.Compatible s v) (r : ℕ) (ν : H →* ℂ) (p : MarkedCycle) :=
  (J.table ν).upper U c d r = p ∧
  weak (dualCover t) (orbitRanks C xs) ((table J).upper U c d r) = forget p

include ha hm hσ

theorem ordinary_prediction
    (hg : C.d = ordinaryGrade (ordinary γ)) (hε : C.ε = C.d)
    (hp : Partition (BMSZ.Orbit.orthogonal (ordinary γ)) xs)
    (a : Vacuum s t γ D.gradingSignature C.gradingSignature η ν)
    (hl : ∀ n < r, FibreData xs (d.layer (preserves d xs) n)) :
    Prediction U c J d r ν (MYD.formula (ordinary γ) xs D.gradingSignature
      C.gradingSignature (((A.reduced (normal_source a)).associated hρ).value (v ∘ ρ))) := by
  have h := ordinary_many_upper U c A J hρ ha hm hg hε hp a hl
  exact ⟨h,(weak_upper J hσ (normal_target a) U c ha r).trans (congrArg forget h)⟩

theorem star_prediction
    (hr : Realizes C b) (hq : quaternionic b) (hp : Partition (BMSZ.Orbit.orthogonal b) xs)
    (a : StarVacuum s t)
    (hl : ∀ n < r, FibreData xs (d.layer (preserves d xs) n)) :
    Prediction U c J d r 1 (MYD.formula b xs D.gradingSignature
      C.gradingSignature (((A.reduced (star_normals a).1).associated hρ).value (v ∘ ρ))) := by
  have h := star_many_upper U c A J hρ ha hm hr hq hp a hl
  exact ⟨h,(weak_upper J hσ (star_normals a).2 U c ha r).trans (congrArg forget h)⟩

theorem ordinary_smaller
    (hg : C.d = ordinaryGrade (ordinary γ)) (hε : C.ε = C.d)
    (hp : Partition (BMSZ.Orbit.orthogonal (ordinary γ)) xs)
    (a : Vacuum s t γ D.gradingSignature C.gradingSignature η ν)
    (τ : PBP) (wp : PPSet) (δ : Bool)
    (hy : ((associated A hρ).value (v ∘ ρ),SectionTen.source (τ.cycle wp).realize δ)
      ∈ paired s (source D xs) (ordinary γ).dual η) :
    Prediction U c J d r ν (MYD.formula (ordinary γ) xs D.gradingSignature
      C.gradingSignature (SectionTen.source (τ.cycle wp).realize δ)) := by
  obtain ⟨he,hl⟩ := smaller_eq ((Realizes.ordinary hg hε).dual c.dual) (correction a)
    (normal_source a) hρ ha A hm τ wp δ hy
  rw [← he]
  exact ordinary_prediction U c A J hρ hσ ha hm hg hε hp a hl

theorem star_smaller
    (hr : Realizes C b) (hq : quaternionic b) (hp : Partition (BMSZ.Orbit.orthogonal b) xs)
    (a : StarVacuum s t)
    (τ : PBP) (wp : PPSet) (δ : Bool)
    (hy : ((associated A hρ).value (v ∘ ρ),SectionTen.source (τ.cycle wp).realize δ)
      ∈ paired s (source D xs) b.dual 1) :
    Prediction U c J d r 1 (MYD.formula b xs D.gradingSignature
      C.gradingSignature (SectionTen.source (τ.cycle wp).realize δ)) := by
  obtain ⟨he,hl⟩ := smaller_eq (hr.dual c.dual) (star_correction a)
    (star_normals a).1 hρ ha A hm τ wp δ hy
  rw [← he]
  exact star_prediction U c A J hρ hσ ha hm hr hq hp a hl

variable {Y : (full s (source D xs)).K} {w : MarkedCycle}

theorem ordinary_intermediate
    (hg : C.d = ordinaryGrade (ordinary γ)) (hε : C.ε = C.d)
    (hp : Partition (BMSZ.Orbit.orthogonal (ordinary γ)) xs)
    (a : Vacuum s t γ D.gradingSignature C.gradingSignature η ν)
    (hy : (Y,w) ∈ paired s (source D xs) (ordinary γ).dual η)
    (h : (associated A hρ).value (v ∘ ρ) ≤ Y)
    (hw : ∀ i : (source D xs).points, forget w i ≤ 1) :
    let z := ((A.reduced (normal_source a)).associated hρ).value (v ∘ ρ)
    z ≤ w ∧ Prediction U c J d r ν
      (MYD.formula (ordinary γ) xs D.gradingSignature C.gradingSignature z) := by
  obtain ⟨_,hz,hl⟩ := below_pair A ((Realizes.ordinary hg hε).dual c.dual) (correction a)
    (normal_source a) hρ ha hm hy h hw
  exact ⟨hz,ordinary_prediction U c A J hρ hσ ha hm hg hε hp a hl⟩

theorem star_intermediate
    (hr : Realizes C b) (hq : quaternionic b) (hp : Partition (BMSZ.Orbit.orthogonal b) xs)
    (a : StarVacuum s t)
    (hy : (Y,w) ∈ paired s (source D xs) b.dual 1)
    (h : (associated A hρ).value (v ∘ ρ) ≤ Y)
    (hw : ∀ i : (source D xs).points, forget w i ≤ 1) :
    let z := ((A.reduced (star_normals a).1).associated hρ).value (v ∘ ρ)
    z ≤ w ∧ Prediction U c J d r 1
      (MYD.formula b xs D.gradingSignature C.gradingSignature z) := by
  obtain ⟨_,hz,hl⟩ := below_pair A (hr.dual c.dual) (star_correction a)
    (star_normals a).1 hρ ha hm hy h hw
  exact ⟨hz,star_prediction U c A J hρ hσ ha hm hr hq hp a hl⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
