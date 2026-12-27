import CombUnipotent.Analysis.IntegralLeviCompareFactor

/-! # Reflections detect all remaining stabilizer characters -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical
universe u
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {η : G →* ℂ} {E F : ILS} {b : Kind} {χ : G → ℂ}
  {A B : isotropy C x →* ℂ} {g : V ≃ₗ[ℂ] V}

variable {l : ℕ} {R : StringFamily C l} (H : Frame R)
  {i : Fin l} {v w : (R.M i).V}
  (hd : (R.M i).space.d = -1) (hv : (R.M i).space.S v = v)
  (hw : (R.M i).space.S w = -w) (he : (R.M i).space.B w v = 1)
open Graded.Levi

theorem factor_probe {a : ℂ} (hd : (R.M i).space.d = 1)
    (hε : (R.M i).space.ε = 1) (ha : a = 1 ∨ a = -1)
    (hg : (R.M i).space.S v = a • v) (hv : (R.M i).space.B v v ≠ 0) :
    Probe C H.X (H.factor i (reflect hd hε hg hv)).val i.val a := by
  let p := reflect hd hε hg hv
  let g := H.factor i p
  have h : H.retract g = Pi.mulSingle i p := H.retract_insert _
  refine ⟨g.prop.2,ha,?_⟩
  intro n b
  by_cases hn : n < l
  · let j : Fin l := ⟨n,hn⟩
    have eq : row C H.X g.val n b = gradeDet (R.M j).space (H.retract g j).val b :=
      H.row_proj g.prop.1 g.prop.2 j b
    change row C H.X g.val n b = if j.val = i.val ∧ b = a then -1 else 1
    rw [eq,h]
    by_cases hj : j = i
    · rw [hj,Pi.mulSingle_eq_same,reflect_grade hd hg hε hv]
      simp [eq_comm]
    rw [Pi.mulSingle_eq_of_ne hj,ite_eq_right (fun h ↦ hj (Fin.ext h.1)),gradeDet]
    exact detOn_id (fun _ _ ↦ rfl)
  have hz : H.X ^ n = 0 := pow_eq_zero_of_le (not_lt.mp hn) H.power
  have he : n ≠ i.val := fun e ↦ hn (e.symm ▸ i.isLt)
  rw [row,trivial_band C _ hz,trivial_band C _ (pow_eq_zero_of_le (Nat.le_succ n) hz),
    div_one,ite_eq_right (fun h ↦ he h.1)]

theorem Datum.unique (e f : Datum s x) (hr : Realizes C b)
    (hx : x ∈ C.p) (hn : IsNilpotent x)
    (h : ∀ n a, C.d = (-1 : ℂ)^n → ∀ j, Probe C x (s.rep j) n a → e.action j = f.action j) :
    e = f := by
  obtain ⟨l,R,H,rfl⟩ := frame_at hr hx hn
  apply Datum.ext
  apply MonoidHom.ext
  intro g
  rw [H.factors e.polynomial,H.factors f.polynomial]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  suffices hh : e.twist.comp (H.factor i) = f.twist.comp (H.factor i) from
    DFunLike.congr_fun hh (H.retract g i)
  rcases (R.M i).space.d_cases with hd|hd
  · have he := H.factor_algebraic e.polynomial i
    have hf := H.factor_algebraic f.polynomial i
    rcases (R.M i).space.ε_cases with hε|hε
    · apply orthogonal_agree hd hε he hf
      intro a ha v hg hv
      let p := H.factor i (reflect hd hε hg hv)
      obtain ⟨j,hj⟩ := s.onto _ p.prop.1
      have hh : Probe C H.X (s.rep j) i.val a := by
        rw [hj]
        exact factor_probe H hd hε ha hg hv
      have eq : (⟨s.rep j,s.compact _,hh.toCentral⟩ : isotropy C H.X) = p := Subtype.ext hj
      change e.twist p = f.twist p
      rw [← eq,← unvacuum_at _ hh.toCentral,← unvacuum_at _ hh.toCentral]
      have hs : C.d = (-1 : ℂ)^i.val := by
        calc
          C.d = C.d * ((-1 : ℂ)^i.val * (-1)^i.val) := by rw [← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]
          _ = _ := by rw [← mul_assoc,R.d,hd,one_mul]
      exact congrArg (s.vacuum j * ·) (h _ _ hs j hh)
    rw [symplectic hd hε he,symplectic hd hε hf]
  exact paired_agree H hd e f

end BMSZ.Analysis.SectionTen.Moment.Cycle
