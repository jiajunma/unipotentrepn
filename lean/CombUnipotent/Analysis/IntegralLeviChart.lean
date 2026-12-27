import CombUnipotent.Analysis.IntegralLeviCayleyArc

/-! # No projective motion on the Cayley chart -/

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


def NoMinus (u : V ≃ₗ[ℂ] V) : Prop := ∀ v, u v = -v → v = 0

namespace CayleyArc

variable {g : isotropy C x}

theorem path (h : NoMinus g.val) :
    ∃ r : ℂ → isotropy C x, r 0 = 1 ∧ r 1 = g ∧
      RationalEnd (domain g) (fun z ↦ (r z).val.toLinearMap) ∧
      RationalEnd (domain g) (fun z ↦ ((r z)⁻¹).val.toLinearMap) := by
  have hh (z) : ∃ r : isotropy C x, z ∈ domain g → ∀ v, r.val (left g z v) = right g z v := by
    by_cases hz : z ∈ domain g
    · obtain ⟨r,hr⟩ := exists_at hz
      exact ⟨r,fun _ ↦ hr⟩
    exact ⟨1,fun h ↦ (hz h).elim⟩
  choose r hr using hh
  have hl : RationalEnd (domain g) (left g) := RationalEnd.affine _ _ _
  have hu : RationalEnd (domain g) (right g) := RationalEnd.affine _ _ _
  have eq (z) (hz : z ∈ domain g) :
      (r z).val.toLinearMap * left g z = right g z := LinearMap.ext (hr z hz)
  have aux (z) (hz : z ∈ domain g) {p : Module.End ℂ V} (hp : p * left g z = right g z) :
      (r z).val.toLinearMap = p := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := (unit.mp hz.1).surjective v
    exact (hr z hz w).trans (DFunLike.congr_fun hp.symm w)
  have he : RationalEnd (domain g) (fun z ↦ (r z).val.toLinearMap) := by
    have hs (z) : ∃ q : Module.End ℂ V, z ∈ domain g → left g z * q = 1 := by
      by_cases hz : z ∈ domain g
      · let e := LinearEquiv.ofBijective _ (unit.mp hz.1)
        exact ⟨e.symm.toLinearMap,fun _ ↦ LinearMap.ext e.apply_symm_apply⟩
      exact ⟨0,fun h ↦ (hz h).elim⟩
    choose q hq using hs
    have hk := hu.mul (hl.inverse (q := q) (fun _ hz ↦ hz.1) hq)
    intro v φ
    refine (hk v φ).congr fun z hz ↦ ?_
    dsimp only
    rw [← eq z hz,mul_assoc,hq z hz,mul_one]
  refine ⟨r,Subtype.ext (LinearEquiv.toLinearMap_injective ?_),
    Subtype.ext (LinearEquiv.toLinearMap_injective ?_),?_,?_⟩
  · exact aux 0 (mem_of_mem_nhds (near_zero h)) (p := 1) (by simp [left,right])
  · apply aux 1 (at_one g)
    rw [left,right,one_smul,one_smul,show 1+g.val.toLinearMap+(1-g.val.toLinearMap)=1+1
      by abel,mul_add,mul_one];abel
  · exact he
  apply he.inverse _ (fun z _ ↦ ?_)
  · intro z _
    exact unit.mpr (r z).val.bijective
  change (r z * (r z)⁻¹).val.toLinearMap = _
  rw [mul_inv_cancel]; rfl

end CayleyArc
namespace AdmissibleSpace
variable {r : ℂ → isotropy C x} (R : AdmissibleSpace s x Y)

section
omit [FiniteDimensional ℂ Y] [FiniteDimensional ℂ V]

def rot (g : isotropy C x) : Module.End ℂ (Module.End ℂ Y) where
  toFun L := R.rep g * L * R.rep g⁻¹
  map_add' _ _ := by rw [mul_add,add_mul]
  map_smul' _ _ := by rw [mul_smul_comm,smul_mul_assoc];rfl

theorem rot_one : R.rot 1 = 1 := by
  apply LinearMap.ext
  intro L
  change R.rep 1 * L * R.rep (1⁻¹) = L
  rw [inv_one,map_one,one_mul,mul_one]

theorem rot_mul (g h : isotropy C x) : R.rot (g*h) = R.rot g * R.rot h := by
  apply LinearMap.ext
  intro L
  change R.rep (g*h) * L * R.rep (g*h)⁻¹ = R.rep g * (R.rep h * L * R.rep h⁻¹) * R.rep g⁻¹
  simp only [mul_inv_rev,map_mul,mul_assoc]

def project : isotropy C x →* (Module.End ℂ Y ≃ₗ[ℂ] Module.End ℂ Y) where
  toFun g :=
    { R.rot g with
      invFun := R.rot g⁻¹
      left_inv := fun L ↦ DFunLike.congr_fun (show R.rot g⁻¹ * R.rot g = 1 by
        rw [← R.rot_mul,inv_mul_cancel,R.rot_one]) L
      right_inv := fun L ↦ DFunLike.congr_fun (show R.rot g * R.rot g⁻¹ = 1 by
        rw [← R.rot_mul,mul_inv_cancel,R.rot_one]) L }
  map_one' := LinearEquiv.toLinearMap_injective R.rot_one
  map_mul' g h := LinearEquiv.toLinearMap_injective (R.rot_mul g h)

end
theorem cayley {g : isotropy C x} (h : NoMinus g.val) : R.project g = 1 := by
  obtain ⟨r,h₀,h₁,hr,hr'⟩ := CayleyArc.path h
  apply LinearEquiv.ext
  intro L
  have he := R.arc hr hr' h₀ (CayleyArc.near_zero h) (CayleyArc.at_one g) L
  rw [h₁] at he
  exact he

end AdmissibleSpace

end BMSZ.Analysis.SectionTen.Moment.Cycle
