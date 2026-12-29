import CombUnipotent.AC.TwistDegree
import CombUnipotent.AC.FullArc

/-! # Testing conjugation and products by scalar coordinates -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical Topology ComplexConjugate
open Filter Graded
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem matrix_test (l : Module.Dual ℂ (matrixLie Q)) :
    ∃ f : Coordinate V, ∀ x : matrixLie Q, f x.val = l x := by
  obtain ⟨p,hp⟩ := Q.g.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Q.g.subtype_injective)
  exact ⟨l.comp p,fun x ↦ congrArg l (DFunLike.congr_fun hp x)⟩

theorem variation_test {p : ℂ → Module.End ℂ V} {u : Module.End ℂ V}
    (h : Variation p u) (l : Coordinate V) :
    HasDerivAt (fun z ↦ l (p z)) (l u) 0 := by
  let e := finBasis ℂ V
  let F (i) := l.comp (LinearMap.smulRightₗ (e.coord i))
  have he (x : Module.End ℂ V) : l x = ∑ j, F j (x (e j)) := by
    conv => lhs;rw [Cycle.expand x,map_sum]
    rfl
  simp_rw [he]
  exact HasDerivAt.fun_sum fun _ _ ↦ h _ _

/-- A fixed finite system of rank one tests suffices for all translates
of the first factor and for one more element, its infinitesimal variation. -/
theorem product_tests (u d : algebra Q) (φ : Module.Dual ℂ (algebra Q)) :
    ∃ n, ∃ f g : Fin n → Module.Dual ℂ (algebra Q),
      (∀ k v, φ (twist k u * v) = ∑ i, f i (twist k u) * g i v) ∧
      ∀ v, φ (d * v) = ∑ i, f i d * g i v := by
  obtain ⟨m,hm⟩ := Theory.MixedBound.exhaustive (pbw Q) u
  obtain ⟨j,hj⟩ := Theory.MixedBound.exhaustive (pbw Q) d
  let U := (pbw Q).V ^ (max m j)
  have : FiniteDimensional ℂ U := Module.Finite.of_fg ((pbw Q).fg.pow _)
  let e := finBasis ℂ U
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let f i := (e.coord i).comp p
  let g i := φ.comp (LinearMap.mul ℂ _ (e i).val)
  have he (x : algebra Q) (hx : x ∈ U) (v : algebra Q) :
      φ (x*v) = ∑ i, f i x * g i v := by
    have ht : p x = ⟨x,hx⟩ := DFunLike.congr_fun hp (⟨x,hx⟩ : U)
    have eq : ∑ i, f i x • (e i).val = x := by
      simpa only [f,LinearMap.comp_apply,Basis.coord_apply,map_sum,map_smul,ht,
        Submodule.subtype_apply] using
        congrArg U.subtype (e.sum_repr (p x))
    calc
      _ = φ ((∑ i, f i x • (e i).val) * v) := by rw [eq]
      _ = _ := by simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]; rfl
  exact ⟨_,f,g,fun k ↦ he _
    ((pow_le_pow_right₀ (pbw Q).unit (le_max_left m j)) (filtered k m hm)),
    he _ ((pow_le_pow_right₀ (pbw Q).unit (le_max_right m j)) hj)⟩

end BMSZ.AC.Isometry
