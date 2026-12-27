import CombUnipotent.Analysis.IntegralLeviFull

/-! # Semisimplicity and the admissible line basis of every actual fibre -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}

variable {k : Kind} {η : G →* ℂ} {M : Type u} [AddCommGroup M] [Module (Poly V) M]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u} (T : RowTests s x)

theorem admissible_basis [Module.Finite (Poly V) M] (hr : Realizes C k)
    (hx : x ∈ C.p) (hn : IsNilpotent x) (hnm : Normal s η)
    (ha : d.Algebraic) (had : FibreAdmissible d x) :
    ∃ (B : Module.Basis (Fin (finrank ℂ (Fibre M x))) ℂ (Fibre M x))
      (e : Fin (finrank ℂ (Fibre M x)) → Datum s x),
      ∀ i j, ∀ h : Central C x (s.rep j),
        d.fibre (inverse_fixes h) (B i) = (e i).action j • B i := by
  obtain ⟨T⟩ := row_tests s hx hn
  have := finite_fibre M x
  obtain ⟨R,hR⟩ := full_action ha had
  obtain ⟨B,hB⟩ := (system T hnm ha).basis
  have hh (i) (j) : ∃ c : ℂ, R.rep (rowLift T j) (B i) = c • B i := by
    obtain ⟨c,hc⟩ := hB i j
    let a := T.lift j
    have he : η a⁻¹ • d.fibre (fixes T j) (B i) = c • B i := hc
    refine ⟨s.vacuum a * (η a * c),?_⟩
    rw [rowLift,hR a (T.probe j).toCentral,LinearMap.smul_apply,mul_smul,mul_smul,← he,
      smul_smul (η a),← map_mul,mul_inv_cancel,map_one,one_smul]
  choose e he using fun i ↦ R.datum T hr hx hn (B i) (B.ne_zero i) (hh i)
  refine ⟨B,e,fun i j h ↦ ?_⟩
  have eq := he i ⟨s.rep j,s.compact _,h⟩
  rw [hR j h,LinearMap.smul_apply,← unvacuum_at _ h, mul_smul] at eq
  exact smul_right_injective _ (char_nonzero _ _) eq

end BMSZ.Analysis.SectionTen.Moment.Cycle
