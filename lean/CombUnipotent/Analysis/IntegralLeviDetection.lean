import CombUnipotent.Analysis.IntegralLeviProjectiveKernel

/-! # Projective action is detected by the active row determinants -/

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

open Graded.Levi
variable {l : ℕ} {D : StringFamily C l} (H : Frame D)
  {U : Type*} [Group U] {χ : C.complexK →* U}
  {v w z y : V} {g : V ≃ₗ[ℂ] V} {p q : C.complexK}

theorem kill_factors [Fintype ι] [DecidableEq ι] {Z : ι → Type*} [∀ i, Group (Z i)]
    (χ : (∀ i, Z i) →* U) (r : ∀ i, Z i)
    (h : ∀ i, χ (Pi.mulSingle i (r i)) = 1) : χ r = 1 := by
  let f (s : Finset ι) (i : ι) := if i ∈ s then r i else 1
  have he (s : Finset ι) : χ (f s) = 1 := by
    induction s using Finset.induction_on with
    | empty => rw [show f ∅ = 1 by funext i; simp [f],map_one]
    | insert j s hj ih =>
      have hu : f (insert j s) = Pi.mulSingle j (r j) * f s := by
        funext i
        by_cases hi : i = j
        · subst i;simp [f,hj]
        simp [f,hi]
      rw [hu,map_mul,h,ih,one_mul]
  simpa [f] using he Finset.univ

namespace AdmissibleSpace
variable (R : AdmissibleSpace s x Y) {k : Kind}

theorem detects (hr : Realizes C k) (hx : x ∈ C.p) (hn : IsNilpotent x)
    (g : isotropy C x) (h : ∀ j, RowActive C x j → row C x g.val j.1 j.2 = 1) :
    R.project g = 1 := by
  obtain ⟨l,D,H,rfl⟩ := frame_at hr hx hn
  obtain ⟨z,_,hz,he⟩ := H.decomposition g
  conv_lhs => rw [he,map_mul,R.cayley (NoMinus.unipotent ⟨_,hz⟩),mul_one]
  apply kill_factors (R.project.comp H.insert) (H.retract g)
  intro i
  have ht : CayleyTrivial (R.project.comp (H.factor i)) :=
    fun p hp ↦ R.cayley (noMinus_factor H i hp)
  apply ht.trivial (H.retract g i)
  intro hd hε a ha
  by_cases hp : 0 < finrank ℂ (C.kernelEndPiece H.X i.val a)
  · have hd' : C.d = (-1:ℂ)^i.val := by
      calc
        C.d = C.d * ((-1:ℂ)^i.val * (-1)^i.val) := by
          rw [← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]
        _ = _ := by rw [← mul_assoc,D.d,hd,one_mul]
    have hε' : C.ε = (-1:ℂ)^i.val := by
      have eq := D.square i
      rw [hd,hε,one_mul] at eq
      have he : C.d * C.d = 1 := by
        rw [hd',← mul_pow,neg_mul_neg,one_mul,one_pow]
      exact (mul_right_cancel₀ (left_ne_zero_of_mul (he.symm ▸ one_ne_zero))
        (eq.trans he.symm)).trans hd'
    have h₀ := h (i.val,a) ⟨hd',hε',ha,hp⟩
    exact (H.row_proj g.prop.1 g.prop.2 i a).symm.trans h₀
  have hz : finrank ℂ ((D.M i).space.S.eigenspace a) = 0 :=
    (H.piece i a).symm.trans (Nat.eq_zero_of_not_pos hp)
  have := Module.finrank_zero_iff.mp hz
  rw [gradeDet,(grade_stable _ _).det,LinearMap.det_eq_one_of_subsingleton]
end AdmissibleSpace

end BMSZ.Analysis.SectionTen.Moment.Cycle
