import CombUnipotent.Analysis.IntegralCycleFormula
import CombUnipotent.Analysis.IntegralMarkOrbitClassify
import CombUnipotent.Analysis.IntegralMarkTraceShape

/-! # Detecting open orbits by graded determinantal minors -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {x y : Module.End ℂ V} {a : ℂ} {xs : DualPart}


def projection (C : ClassicalSpace V) (a : ℂ) : Module.End ℂ V :=
  (2⁻¹ : ℂ) • (LinearMap.id + a • C.S)

omit [FiniteDimensional ℂ V] in
theorem projection_fixed {v : V} (ha : a*a = 1) (hv : v ∈ C.S.eigenspace a) :
    projection C a v = v := by
  change (2⁻¹:ℂ) • (v + a • C.S v) = v
  rw [Module.End.mem_eigenspace_iff.mp hv,smul_smul,ha,one_smul,← two_smul ℂ v,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),
    one_smul]

omit [FiniteDimensional ℂ V] in
theorem projection_mem (hx : x ∈ C.p) (n : ℕ) (ha : a*a = 1) (v : V) :
    projection C a ((x^n) v) ∈ layer C x n a := by
  let u := (x^n) v
  have hu : u ∈ range (x^n) := ⟨v,rfl⟩
  have hs := range_grade hx n hu
  exact Submodule.smul_mem _ _ ⟨Module.End.mem_eigenspace_iff.mpr (grade_project C ha u),
    Submodule.add_mem _ hu (Submodule.smul_mem _ _ hs)⟩

theorem layer_minor (C : ClassicalSpace V) (x : Module.End ℂ V) (n : ℕ) (ha : a*a = 1) :
    ∃ f : Poly V, ev x f = 1 ∧ ∀ y ∈ C.p, ev y f ≠ 0 →
      finrank ℂ (layer C x n a) ≤ finrank ℂ (layer C y n a) := by
  let U := layer C x n a
  let b := Module.finBasis ℂ U
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr U.subtype_injective)
  choose s hs using fun i ↦ (b i).property.2
  let l := fun i ↦ (b.coord i).comp p
  have h : Infinitesimal.Jet (Infinitesimal.point x) (Infinitesimal.point 0)
      (fun _ ↦ 0) := by
    constructor <;> intros <;> simp [Infinitesimal.point]
  choose g hg _ using fun i j ↦ Infinitesimal.power_entry h n (s j)
    ((l i).comp (projection C a))
  let M : Matrix _ _ (Poly V) := Matrix.of g
  refine ⟨M.det,?_,?_⟩
  · rw [RingHom.map_det]
    suffices (ev x).mapMatrix M = 1 by rw [this,Matrix.det_one]
    ext i j
    change ev x (g i j) = _
    rw [hg,LinearMap.comp_apply,hs,projection_fixed ha (b j).property.1]
    change b.coord i (p (U.subtype (b j))) = _
    rw [← LinearMap.comp_apply p U.subtype,hp,LinearMap.id_apply,Basis.coord_apply,
      Basis.repr_self,Finsupp.single_apply,Matrix.one_apply]
  intro y hy hn
  rw [RingHom.map_det] at hn
  let T := layer C y n a
  let f := (LinearMap.pi l).comp T.subtype
  let v := fun i ↦ (⟨_,projection_mem hy n ha (s i)⟩ : T)
  have hm : ((ev y).mapMatrix M).col = f ∘ v := by
    funext i j
    exact hg j i y
  have hi := Matrix.linearIndependent_cols_of_det_ne_zero hn
  rw [hm] at hi
  simpa only [Fintype.card_fin] using (LinearIndependent.of_comp f hi).fintype_card_le_finrank

end BMSZ.Analysis.SectionTen.Moment.Cycle
