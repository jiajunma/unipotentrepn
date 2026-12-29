import CombUnipotent.AC.Geometry
import CombUnipotent.Analysis.IntegralCycleBasis

/-! # A frame near the base point of an affine homogeneous space

Generalize the lifted-basis argument of IntegralCycleBasis from orbit
ideals in a polynomial ring to an arbitrary affine algebra and its
equivariant module. The basis on the open set is a consequence of
transitivity and finite generation.
-/

noncomputable section
namespace BMSZ.AC.Evaluation
open Module Analysis.SectionTen.Moment
open scoped Classical Pointwise

variable {G A X : Type} [Group G] [CommRing A] [Algebra ℂ A]
  [AddCommGroup X] [Module ℂ X] [Module A X] [IsScalarTower ℂ A X]

abbrev sub (z : A →ₐ[ℂ] ℂ) (X : Type) [AddCommGroup X] [Module A X] :=
  multiple X (RingHom.ker z.toRingHom)

abbrev space (z : A →ₐ[ℂ] ℂ) (X : Type) [AddCommGroup X] [Module A X] :=
  X ⧸ sub z X

def out (z : A →ₐ[ℂ] ℂ) (X : Type) [AddCommGroup X] [Module ℂ X]
    [Module A X] [IsScalarTower ℂ A X] : X →ₗ[ℂ] space z X :=
  (sub z X).mkQ.restrictScalars ℂ

theorem scalar (z : A →ₐ[ℂ] ℂ) (a : A) (v : space z X) :
    a • v = z a • v := by
  obtain ⟨x,rfl⟩ := (sub z X).mkQ_surjective v
  rw [← IsScalarTower.algebraMap_smul A (z a),← sub_eq_zero,← sub_smul,← map_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply Submodule.smul_mem_smul _ (show x ∈ (⊤ : Submodule A X) from trivial)
  apply RingHom.mem_ker.mpr
  change z (a - algebraMap ℂ A (z a)) = 0
  rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]

theorem finite (z : A →ₐ[ℂ] ℂ) (X : Type) [AddCommGroup X] [Module ℂ X]
    [Module A X] [IsScalarTower ℂ A X] [Module.Finite A X] :
    FiniteDimensional ℂ (space z X) := by
  obtain ⟨n,a,h⟩ := Module.Finite.exists_fin (R := A) (M := space z X)
  refine ⟨Submodule.fg_def.mpr ⟨Set.range a,Set.finite_range a,eq_top_iff.mpr ?_⟩⟩
  intro w _
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp
    (show w ∈ Submodule.span A (Set.range a) from by rw [h]; trivial)
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    ⟨fun j ↦ z (c j),Finset.sum_congr rfl fun _ _ ↦ (scalar z _ _).symm⟩

/-- Data of the transitive action, the base point and the semilinear module. -/
structure Action (G A X : Type) [Group G] [CommRing A] [Algebra ℂ A]
    [AddCommGroup X] [Module ℂ X] [Module A X] where
  r : G →* (A ≃ₐ[ℂ] A)
  z : A →ₐ[ℂ] ℂ
  transitive : ∀ y : A →ₐ[ℂ] ℂ, ∃ g, ∀ a, y a = z (r g a)
  k : G →* Module.End ℂ X
  semi : ∀ g a x, k g (a • x) = (r g a) • k g x

namespace Action
variable (D : Action G A X)

def point (g : G) : A →ₐ[ℂ] ℂ := D.z.comp (D.r g).toAlgHom

def value (g : G) : X →ₗ[ℂ] space D.z X := (out D.z X).comp (D.k g)

omit [IsScalarTower ℂ A X] in
theorem point_one (a : A) : D.point 1 a = D.z a := by
  simp [point]

theorem value_one (x : X) : D.value 1 x = out D.z X x := by
  simp [value]

theorem value_mul (g h : G) (x : X) : D.value (g*h) x = D.value g (D.k h x) := by
  simp [value]

omit [IsScalarTower ℂ A X] in
theorem point_mul (g h : G) (a : A) : D.point (g*h) a = D.point g (D.r h a) := by
  simp [point]

theorem value_smul (g : G) (a : A) (x : X) :
    D.value g (a • x) = D.point g a • D.value g x := by
  change (sub D.z X).mkQ (D.k g (a • x)) = _
  rw [D.semi,map_smul,scalar]
  rfl

theorem value_onto (g : G) : Function.Surjective (D.value g) := by
  intro v
  obtain ⟨x,rfl⟩ := (sub D.z X).mkQ_surjective v
  exact ⟨D.k g⁻¹ x,by rw [← value_mul,mul_inv_cancel,value_one];rfl⟩

/-- On a principal open at the chosen point, lifts of a basis
generate with one common denominator. -/
theorem lift [Module.Finite A X] :
    ∃ (b : Fin (finrank ℂ (space D.z X)) → X) (a : A), D.z a = 1 ∧
      ∀ x : X, a • x ∈ Submodule.span A (Set.range b) := by
  let _ := finite D.z X
  let B := finBasis ℂ (space D.z X)
  let S := sub D.z X
  choose b hb using fun i ↦ S.mkQ_surjective (B i)
  let T := Submodule.span A (Set.range b)
  have hl : ⊤ ≤ T ⊔ (RingHom.ker D.z.toRingHom) • (⊤ : Submodule A X) := by
    intro x _
    let c := B.repr (S.mkQ x)
    let y := ∑ i, algebraMap ℂ A (c i) • b i
    refine Submodule.mem_sup.mpr ⟨y,(Submodule.mem_span_range_iff_exists_fun _).mpr
      ⟨_,rfl⟩,x - y,?_,by abel⟩
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ (x - y) = 0
    rw [map_sub,sub_eq_zero]
    symm
    dsimp only [y]
    rw [map_sum]
    simp_rw [map_smul,hb,IsScalarTower.algebraMap_smul]
    exact B.sum_repr _
  obtain ⟨a,ha,h⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_rfl hl
  refine ⟨b,a,?_,fun x ↦ h (Submodule.smul_mem_pointwise_smul x a _ Submodule.mem_top)⟩
  have h₁ : D.z (a - 1) = 0 := RingHom.mem_ker.mp ha
  rwa [map_sub,map_one,sub_eq_zero] at h₁

variable {a : A} {b : Fin (finrank ℂ (space D.z X)) → X}
  (hb : ∀ x : X, a • x ∈ Submodule.span A (Set.range b))

include hb

theorem frame_surj {g : G} (h : D.point g a ≠ 0) (v : space D.z X) :
    ∃ c : Fin (finrank ℂ (space D.z X)) → ℂ, ∑ i, c i • D.value g (b i) = v := by
  obtain ⟨x,rfl⟩ := D.value_onto g v
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hb x)
  have he := congrArg (D.value g) hc
  rw [map_sum] at he
  simp_rw [value_smul] at he
  refine ⟨fun i ↦ (D.point g a)⁻¹ * D.point g (c i),?_⟩
  simp_rw [mul_smul]
  rw [← Finset.smul_sum,he,smul_smul,inv_mul_cancel₀ h,one_smul]

theorem frame_independent [Module.Finite A X] {g : G} (h : D.point g a ≠ 0) :
    LinearIndependent ℂ (fun i ↦ D.value g (b i)) := by
  let _ := finite D.z X
  apply linearIndependent_of_top_le_span_of_card_eq_finrank _ (Fintype.card_fin _)
  intro v _
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr (D.frame_surj hb h v)

end Action
end BMSZ.AC.Evaluation
