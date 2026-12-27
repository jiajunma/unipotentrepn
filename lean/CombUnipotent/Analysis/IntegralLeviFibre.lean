import CombUnipotent.Analysis.IntegralLeviPowers
import CombUnipotent.Analysis.IntegralCycleLineData

/-! # Descent of the twisted fibre character to the actual matrix stabilizer -/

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

omit [FiniteDimensional ℂ W]

def vector (L : Line d y χ) : Module.Dual ℂ M :=
  L.trivialization.toLinearMap ∘ₗ
    ((multiple M (point y).asIdeal).mkQ.restrictScalars ℂ)

theorem vector_onto (L : Line d y χ) : Function.Surjective (vector L) := by
  intro a
  obtain ⟨m,hm⟩ := (multiple M (point y).asIdeal).mkQ_surjective (L.trivialization.symm a)
  exact ⟨m,(congrArg L.trivialization hm).trans (L.trivialization.apply_symm_apply _)⟩

theorem inverse_fixes (hi : Central D y (s.rep i)) : (s.rep i⁻¹).conj y = y := by
  rw [map_inv]
  apply LinearMap.ext
  intro x
  change (s.rep i).symm (y (s.rep i x)) = y x
  rw [hi.commute,LinearEquiv.symm_apply_apply]

theorem vector_action (L : Line d y χ) (hi : Central D y (s.rep i)) (m : M) :
    vector L (d.twist i m) = (s.vacuum i * χ i) * vector L m := by
  rw [Polarized.Compatible.twist_apply,map_smul,smul_eq_mul,mul_assoc]
  congr 1
  change L.trivialization ((multiple M (point y).asIdeal).mkQ (u i m)) =
    χ i * L.trivialization ((multiple M (point y).asIdeal).mkQ m)
  rw [← d.fibre_mk (inverse_fixes hi),L.scalar,map_smul,smul_eq_mul]

theorem matrix_character (L : Line d y χ) (h : d.Algebraic) :
    ∃ f : isotropy D y →* ℂ, Levi.AlgebraicOn f ∧ ∀ (i : G) (h : Central D y (s.rep i)),
      f ⟨s.rep i,s.compact i,h⟩ = s.vacuum i * χ i := by
  obtain ⟨m,hm⟩ := vector_onto L 1
  obtain ⟨F,hF,e⟩ := h m
  obtain ⟨P,hP⟩ := hF.profile (vector L)
  have he (i : G) : ev (s.rep i).toLinearMap P = vector L (d.twist i m) :=
    (hP _).trans (congrArg (vector L) (e i))
  have hs (i : G) (hi : Central D y (s.rep i)) :
      ev (s.rep i).toLinearMap P = s.vacuum i * χ i := by
    rw [he,vector_action L hi,hm,mul_one]
  let f : isotropy D y →* ℂ :=
    { toFun := fun g ↦ ev g.val.toLinearMap P
      map_one' := by
        have ho := he 1
        rw [map_one,map_one,one_apply_eq_self,hm] at ho
        exact ho
      map_mul' := by
        rintro ⟨g,hg⟩ ⟨k,hk⟩
        obtain ⟨i,rfl⟩ := s.onto g hg.1
        obtain ⟨j,rfl⟩ := s.onto k hk.1
        change ev (s.rep i * s.rep j).toLinearMap P = ev (s.rep i).toLinearMap P *
          ev (s.rep j).toLinearMap P
        rw [← map_mul,he,map_mul,mul_apply_eq_comp,vector_action L hg.2,hs i hg.2,he] }
  exact ⟨f,⟨P,fun _ ↦ rfl⟩,hs⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle
