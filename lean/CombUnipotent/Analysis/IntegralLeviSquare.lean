import CombUnipotent.Analysis.IntegralLeviAdmissible

/-! # A first-order test on the fibre itself with no choice of line or character -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical
universe u
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type u} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}

open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {b : Kind}

/-- For each tangent direction of the stabilizer, the square of the actual
fibre action has first variation equal to the adjoint trace times the identity. -/
def FibreAdmissible (d : Polarized.Compatible s u) (y : Module.End ℂ W) :=
  ∀ p ∈ central D y, ∀ k, ∀ h : Curve s y p k, ∀ m : Fibre M y,
    ∀ φ : Module.Dual ℂ (Fibre M y),
      HasDerivAt (fun z ↦ φ (((d.fibre (inverse_fixes (h.central z)))^2) m))
        (tr (ad p) (central D y) * φ m) 0

omit [FiniteDimensional ℂ W] in
theorem subsingleton_admissible [Subsingleton (Fibre M y)] (d : Polarized.Compatible s u) :
    FibreAdmissible d y := by
  intro p hp k h m φ
  rw [Subsingleton.elim m 0]
  simp only [map_zero,mul_zero]
  exact hasDerivAt_const _ _

omit [FiniteDimensional ℂ W] in
theorem fibre_iff (L : Line d y χ) : FibreAdmissible d y ↔ SquareCondition s y χ := by
  have he (p) (k) (h : Curve s y p k) (m : Fibre M y) (φ : Module.Dual ℂ (Fibre M y)) :
      (fun z ↦ φ (((d.fibre (inverse_fixes (h.central z)))^2) m)) =
        fun z ↦ χ (k z)^2 * φ m := by
    funext z
    rw [pow_two,mul_apply_eq_comp,L.scalar,L.scalar,smul_smul,← pow_two,
      map_smul,smul_eq_mul]
  constructor
  · intro h p hp k hk
    have hs := h p hp k hk (L.trivialization.symm 1) L.trivialization.toLinearMap
    rw [he p k hk] at hs
    simpa using hs
  intro h p hp k hk m φ
  rw [he p k hk]
  exact (h p hp k hk).mul_const _

variable {xs : DualPart}

def FibreData (xs : DualPart) (d : Polarized.Compatible s u) :=
  ∀ i : (source D xs).points, FibreAdmissible d ((source D xs).matrix i)

omit [FiniteDimensional ℂ V]

theorem ordinary_data (hr : Realizes D (ordinary γ).dual)
    (v : Vacuum s t γ w z η ν) (ha : d.Algebraic) (h : FibreData xs d) :
    LineData η (ordinary γ) xs d (fun R ↦ Admissible R γ) := by
  intro i y χ L
  have hy := ((orbitRanks_placed D _).2 _ i.prop).1
  obtain ⟨E,⟨r⟩,hE,ht⟩ := levi_reading hr hy ((source D xs).column i i.prop).nilpotent
    (correction v) ha L
  exact ⟨E,r,(admissible_iff r v).mpr ((fibre_iff L).mp (h i)),hE,ht⟩

theorem star_data (hr : Realizes D b.dual)
    (v : StarVacuum s t) (ha : d.Algebraic) (h : FibreData xs d) :
    LineData 1 b xs d LinearAdmissible := by
  intro i y χ L
  have hy := ((orbitRanks_placed D _).2 _ i.prop).1
  obtain ⟨E,⟨r⟩,hE,ht⟩ := levi_reading hr hy ((source D xs).column i i.prop).nilpotent
    (star_correction v) ha L
  exact ⟨E,r,(linear_iff r).mpr ((fibre_iff L).mp (h i)),hE,ht⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle
