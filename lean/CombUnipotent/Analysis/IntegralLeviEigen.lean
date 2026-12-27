import CombUnipotent.Analysis.IntegralLeviDetection

/-! # Eigenvectors of the row probes are full isotropy eigenvectors -/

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


variable {k : Kind} (T : RowTests s x) (R : AdmissibleSpace s x Y)

def rowLift (i : T.rows) : isotropy C x :=
  ⟨s.rep (T.lift i),s.compact _,(T.probe i).toCentral⟩

theorem coordinate_one {v : Y} (hv : v ≠ 0) :
    ∃ φ : Module.Dual ℂ Y, φ v = 1 := by
  let e := Module.finBasis ℂ Y
  obtain ⟨i,hi⟩ : ∃ i, e.coord i v ≠ 0 := by
    by_contra! h
    exact hv (e.ext_elem (fun i ↦ by rw [map_zero];exact h i))
  exact ⟨(e.coord i v)⁻¹ • e.coord i,by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hi]⟩

namespace AdmissibleSpace

omit [FiniteDimensional ℂ V] in
theorem scalar (g : isotropy C x) (h : R.project g = 1) (v : Y) (hv : v ≠ 0) :
    ∃ c : ℂ, R.rep g v = c • v := by
  obtain ⟨φ,hφ⟩ := coordinate_one hv
  let L := φ.smulRight v
  have he := DFunLike.congr_fun h L
  change R.rep g * L * R.rep g⁻¹ = L at he
  have hf := congrArg (· * R.rep g) he
  rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one] at hf
  have hh := DFunLike.congr_fun hf v
  change R.rep g (φ v • v) = φ (R.rep g v) • v at hh
  rw [hφ,one_smul] at hh
  exact ⟨_,hh⟩

theorem all_eigen (hr : Realizes C k) (hx : x ∈ C.p) (hn : IsNilpotent x)
    (v : Y) (hv : v ≠ 0) (h : ∀ i, ∃ c : ℂ, R.rep (rowLift T i) v = c • v)
    (g : isotropy C x) : ∃ c : ℂ, R.rep g v = c • v := by
  choose χ hχ hs hrow using fun i : T.rows ↦
    active_sign hr hx hn i.val ((T.active _).mp i.prop)
  have step (S : Finset T.rows) : ∃ u : isotropy C x, (∃ c : ℂ, R.rep u v = c • v) ∧
      ∀ j, χ j u = if j ∈ S then -1 else 1 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,⟨1,by rw [map_one,one_smul];rfl⟩,by simp⟩
    | insert i S hi ih =>
      obtain ⟨u,⟨c,hc⟩,hu⟩ := ih
      obtain ⟨d,hd⟩ := h i
      refine ⟨rowLift T i * u,⟨c*d,?_⟩,fun j ↦ ?_⟩
      · rw [map_mul,mul_apply_eq_comp,hc,map_smul,hd,smul_smul]
      rw [map_mul,hu,hrow]
      change row C x (s.rep (T.lift i)) _ _ * _ = _
      rw [(T.probe i).test]
      by_cases e : j = i
      · subst j;simp [hi]
      have he : ¬(j.val.1 = i.val.1 ∧ j.val.2 = i.val.2) :=
        fun h ↦ e (Subtype.ext (Prod.ext h.1 h.2))
      simp [he,e]
  obtain ⟨u,⟨c,hc⟩,hu⟩ := step (Finset.univ.filter fun i ↦ χ i g = -1)
  have hg : R.project (g*u⁻¹) = 1 := by
    apply R.detects hr hx hn
    intro j hj
    let i : T.rows := ⟨j,(T.active _).mpr hj⟩
    have eq : χ i u = χ i g := by
      rw [hu]
      rcases sq_eq_one_iff.mp (hs i g) with he|he <;> norm_num [he]
    change row C x (g*u⁻¹).val i.val.1 i.val.2 = 1
    rw [← hrow,map_mul,← eq,← map_mul,mul_inv_cancel,map_one]
  obtain ⟨d,hd⟩ := R.scalar _ hg v hv
  refine ⟨c*d,?_⟩
  conv_lhs => rw [← inv_mul_cancel_right g u,map_mul,mul_apply_eq_comp,hc,map_smul,hd,smul_smul]

end AdmissibleSpace

end BMSZ.Analysis.SectionTen.Moment.Cycle
