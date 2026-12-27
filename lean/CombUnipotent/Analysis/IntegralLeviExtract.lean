import CombUnipotent.Analysis.IntegralLeviEigen

/-! # Isotropy line extracted from an eigenvector -/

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


namespace AdmissibleSpace
variable {k : Kind} (T : RowTests s x) (R : AdmissibleSpace s x Y)

theorem datum (hr : Realizes C k) (hx : x ∈ C.p) (hn : IsNilpotent x)
    (v : Y) (hv : v ≠ 0) (h : ∀ i, ∃ c : ℂ, R.rep (rowLift T i) v = c • v) :
    ∃ e : Datum s x, ∀ g, R.rep g v = e.twist g • v := by
  obtain ⟨φ,hφ⟩ := coordinate_one hv
  have he (g) : R.rep g v = φ (R.rep g v) • v := by
    obtain ⟨c,hc⟩ := R.all_eigen T hr hx hn v hv h g
    rw [hc,map_smul,hφ,smul_eq_mul,mul_one]
  let A : isotropy C x →* ℂ :=
    { toFun := fun g ↦ φ (R.rep g v)
      map_one' := by rw [map_one,one_apply_eq_self,hφ]
      map_mul' := by
        intro g l
        rw [map_mul,mul_apply_eq_comp,he l,map_smul,map_smul,smul_eq_mul,mul_comm,map_smul,hφ,smul_eq_mul,mul_one] }
  have hs : SquareCondition s x (unvacuum s x A) := by
    intro p hp j hj
    have eq (z) :
        φ ((((s.vacuum (j z))⁻¹ ^ 2) •
          (R.rep ⟨s.rep (j z),s.compact _,hj.central z⟩)^2) v) =
          unvacuum s x A (j z) ^ 2 := by
      let g : isotropy C x := ⟨s.rep (j z),s.compact _,hj.central z⟩
      rw [unvacuum,dite_eq_left (hj.central z),LinearMap.smul_apply,pow_two (R.rep _),
        mul_apply_eq_comp,he g,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      change _ * (A g * A g) = (A g / s.vacuum (j z)) ^ 2
      rw [div_eq_mul_inv,mul_pow,inv_pow,mul_comm,← pow_two]
    have ht := R.square p hp j hj v φ
    simp_rw [eq] at ht
    simp only [LinearMap.smul_apply,one_apply_eq_self,map_smul,hφ,smul_eq_mul,mul_one] at ht
    exact ht
  exact ⟨⟨A,R.algebraic v φ,hs⟩,he⟩

end AdmissibleSpace

end BMSZ.Analysis.SectionTen.Moment.Cycle
