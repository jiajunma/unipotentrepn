import CombUnipotent.Theory.FineMatrixBlocks

/-! # An isotropic flag and its compact coordinate representation -/

noncomputable section

namespace BMSZ.Theory.FineMatrix
open BMSZ.Orbit
open GLUnitary (standard)
open GoodUnitary (Slots)
open ClassicalSpace (Coord)
open Matrix
open scoped Classical ComplexConjugate

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ}

/-- The input from the real group, allowing a covering kernel. Only the
determinant-one real points have to lift, even in odd orthogonal rank. -/
structure Model (C : ClassicalSpace V) (G : Type) [Group G] where
  act : G →* C.realGroup
  covers : ∀ u : C.realGroup, LinearMap.det u.val.toLinearMap = 1 → ∃ g, act g = u

/-- A real isotropic inclusion, a projection along a compact stable
complement, and diagonal lifts of orthogonal transformations. -/
structure Frame (C : ClassicalSpace V) (n : ℕ) where
  inl : Coord n →ₗ[ℂ] V
  read : V →ₗ[ℂ] Coord n
  section_ : ∀ x, read (inl x) = x
  isotropic : ∀ x y, C.B (inl x) (inl y) = 0
  real : ∀ x, C.J (inl x) = inl (star x)
  metric : ∃ c : ℂ, c ≠ 0 ∧ ∀ x y, C.h (inl x) (inl y) = c * (x ⬝ᵥ star y)
  stable : ∀ u : C.compactGroup, ∀ x, read x = 0 → read (u.val x) = 0
  lift : ∀ M : Matrix (Fin n) (Fin n) ℝ, M ∈ Matrix.orthogonalGroup _ ℝ →
    ∃ u : C.compactGroup, LinearMap.det u.val.toLinearMap = 1 ∧
      ∀ x, u.val (inl x) = inl (M.map Complex.ofReal *ᵥ x)

namespace Model
variable (D : Model C G) (F : Frame C n)

/-- Inverse image of the centralizer of the Cartan operator. -/
def compact := C.compactGroup.comap (C.realGroup.subtype.comp D.act)

/-- Read coordinates on the isotropic frame after applying a group element. -/
def matrix (g : G) :=
  LinearMap.toMatrix' (F.read ∘ₗ (D.act g).val.toLinearMap ∘ₗ F.inl)

theorem matrix_apply (g : G) (x : Coord n) :
    D.matrix F g *ᵥ x = F.read ((D.act g).val (F.inl x)) :=
  LinearMap.toMatrix'_mulVec _ _

theorem matrix_one : D.matrix F 1 = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [D.matrix_apply,map_one,Matrix.one_mulVec]
  exact F.section_ x

/-- A compact element acts on the quotient by the kernel of the reading map. -/
theorem read_compact (k : D.compact) (x : V) :
    F.read ((D.act k).val x) = D.matrix F k *ᵥ F.read x := by
  have h := F.stable ⟨(D.act k).val,k.property⟩ (x - F.inl (F.read x)) (by
    rw [map_sub,F.section_,sub_self])
  rw [map_sub,map_sub] at h
  rw [D.matrix_apply]
  exact sub_eq_zero.mp h

/-- The compact representation, independent of the parabolic and of the painting. -/
def rho : D.compact →* Matrix (Fin n) (Fin n) ℂ where
  toFun k := D.matrix F k
  map_one' := D.matrix_one F
  map_mul' k l := by
    apply Matrix.mulVec_injective
    funext x
    change D.matrix F (k.val * l.val) *ᵥ x = (D.matrix F k * D.matrix F l) *ᵥ x
    rw [D.matrix_apply,map_mul,← Matrix.mulVec_mulVec,D.matrix_apply F l]
    exact D.read_compact F k _

theorem diagonal (M : Matrix (Fin n) (Fin n) ℝ) (hM : M ∈ Matrix.orthogonalGroup _ ℝ) :
    ∃ k : D.compact, ∀ x, (D.act k).val (F.inl x) = F.inl (M.map Complex.ofReal *ᵥ x) := by
  obtain ⟨u,hu,he⟩ := F.lift M hM
  obtain ⟨g,hg⟩ := D.covers ⟨u.val,u.property.1⟩ hu
  have hk : g ∈ D.compact := by
    change (D.act g).val ∈ C.compactGroup
    rw [hg]
    exact u.property
  refine ⟨⟨g,hk⟩,?_⟩
  change ∀ x, (D.act g).val (F.inl x) = _
  rw [hg]
  exact he

/-- In particular the irreducibility and separation test for the exterior
types needs no additional compact-image hypothesis. -/
theorem contains : FineExterior.ContainsO (D.rho F) := by
  intro M hM
  obtain ⟨k,hk⟩ := D.diagonal F M hM
  refine ⟨k,Matrix.mulVec_injective ?_⟩
  funext x
  change D.matrix F k *ᵥ x = _
  rw [D.matrix_apply,hk,F.section_]

variable [TopologicalSpace G]

/-- Coordinate continuity suffices even when the abstract carrier of the
classical space was introduced with no topology. -/
def Coefficients : Prop :=
  ∀ (x : V) (f : V →ₗ[ℂ] ℂ), Continuous (fun g ↦ f ((D.act g).val x))

theorem matrix_continuous (hc : D.Coefficients) : Continuous (D.matrix F) := by
  apply continuous_matrix
  intro i j
  exact hc (F.inl (Pi.single j 1)) ((LinearMap.proj i).comp F.read)

theorem rho_continuous (hc : D.Coefficients) : Continuous (D.rho F) :=
  (D.matrix_continuous F hc).comp continuous_subtypeVal

end Model

end BMSZ.Theory.FineMatrix
