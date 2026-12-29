import CombUnipotent.Analysis.IntegralCycleFamilyGeometry

/-!
# The marked prediction for an algebraic source

The rank-ideal calculation in the chart argument of the smooth upper
bound already applies to the associated graded module. Retain the
prediction in the full stabilizer group before taking any quotient.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open scoped Classical Fibres

variable {G H : Type} [Group G] [Group H] {S A : ClassicalGroup} {xs : DualPart}
  {s : PolarOrbit.Cover G A.space} {t : PolarOrbit.Cover H S.space}
  {η : G →* ℂ} {ν : H →* ℂ} {w : MarkedCycle}
  {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (MvPolynomial ι ℂ)] [Algebra (Poly S.V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly A.V) (Poly S.V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly A.V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly A.V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly S.V) (MvPolynomial ι ℂ)]
  {aa : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {bb : TargetMove (Poly A.V) (Poly S.V) H aa}
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {M : Type} [AddCommGroup M] [Module (Poly A.V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly A.V) M] [IsNoetherian (Poly A.V) M]
  {v : G → M →+ M} {d : Polarized.Compatible s v} {m : ℕ}
  {K : Type} {ρ : K → G}

theorem algebraic_prediction (U : PolynomialActions s t β aa bb)
    (c : Polarized S.space A.space xs α β)
    (L : Indexed s (source A.space xs)) (J : Indexed (dualCover t) (orbitRanks S.space xs))
    (hρ : Covers s ρ) (hdual : A.sig.kind = S.sig.kind.dual)
    (hp : Partition (BMSZ.Orbit.orthogonal S.sig.kind) xs) (hv : Law s t η ν)
    (ha : d.Algebraic) (hm : power M (input A.space xs) m = ⊥)
    (hw : MultiplicityFree w)
    (hy : ((associated L hρ).value (v ∘ ρ),w) ∈ paired s (source A.space xs) A.sig.kind η) :
    let p := MYD.formula S.sig.kind xs A.space.gradingSignature S.space.gradingSignature w
    MultiplicityFree p ∧ PairedPrediction U c J d m S.sig.kind ν p := by
  refine ⟨hw.formula (paired_fibre L hy) _ _ _,?_⟩
  obtain ⟨hx,_,hl⟩ := below_pair L (kind A) hv.left.2 hv.left.1 hρ ha hm hy le_rfl
    (fun i ↦ hw.weak_le_one i)
  have hz : ((L.reduced hv.left.1).associated hρ).value (v ∘ ρ) = w :=
    paired_unique L (kind A) hv.left.2 hx hy rfl
  have hs := valid A
  have ht := valid S
  rw [hdual] at hs
  have hr := kind S
  rcases hv with ⟨γ,hk,a⟩|⟨hq,a,rfl,rfl⟩
  · rw [hk] at hs ht hr hp ⊢
    have hε : S.space.ε = S.space.d := by
      rw [hr.2,hr.1]
      cases γ <;> rfl
    rw [← hz]
    exact ordinary_paired U c L J hρ ha hm hr.1 hε hp a hs ht hl
  rw [← hz]
  exact star_paired U c L J hρ ha hm hr hq hp a hs ht hl

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
