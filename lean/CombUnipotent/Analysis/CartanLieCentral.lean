import CombUnipotent.Analysis.CartanLieDimension

/-! # Splitting the compact centralizer by one regular commutator -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

def central (H : Seed C R) : Submodule ℝ (Module.End ℂ V) where
  carrier := {A | A ∈ real C ∧ C.theta A = A ∧ bracket H H.t A = 0}
  zero_mem' := ⟨(real C).zero_mem,map_zero _,map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,hx',hx''⟩ ⟨hy,hy',hy''⟩
    exact ⟨(real C).add_mem hx hy,by rw [map_add,hx',hy'],by rw [map_add,hx'',hy'',add_zero]⟩
  smul_mem' := by
    rintro c x ⟨hx,hx',hx''⟩
    exact ⟨(real C).smul_mem c hx,by rw [LinearMap.map_smul_of_tower,hx'],
      by rw [LinearMap.map_smul_of_tower,hx'',smul_zero]⟩

theorem central_acts (z : central H) : Acts H 0 z.val :=
  acts_zero_of_bracket H.regular z.property.2.2

theorem bracket_mem (H : Seed C R) {X : Module.End ℂ V}
    (hX : X ∈ real C) (hx : C.theta X = X) :
    bracket H H.t X ∈ noncompact C := by
  have ha := gen_real H H.t
  refine ⟨⟨C.lie_mem_g hX.1 ha.1,?_⟩,?_⟩
  · intro x
    change C.J (X (gen H H.t x) - gen H H.t (X x)) =
      X (gen H H.t (C.J x)) - gen H H.t (X (C.J x))
    rw [map_sub,hX.2 _,ha.2 _,ha.2 _,hX.2 _]
  · change C.theta (X * gen H H.t - gen H H.t * X) = -(X * gen H H.t - gen H H.t * X)
    rw [map_sub,C.theta_mul,C.theta_mul,hx,gen_theta,neg_mul,mul_neg,neg_sub_neg,neg_sub]

namespace Positive
variable (P : Positive H)

def plus : Pos R →ₗ[ℝ] Module.End ℂ V :=
  P.sum + (C.theta.restrictScalars ℝ).comp P.sum

theorem plus_apply (x) : P.plus x = P.sum x + C.theta (P.sum x) := rfl

theorem plus_mem (x) : P.plus x ∈ real C ∧ C.theta (P.plus x) = P.plus x := by
  rw [plus_apply]
  exact ⟨(real C).add_mem (P.sum_mem x) (theta_real (P.sum_mem x)),
    by rw [map_add,C.theta_sq,add_comm]⟩

def delta (H : Seed C R) (x : Pos R) : Pos R := fun a ↦ x a * R.rootVal H.t a

theorem delta_inj (H : Seed C R) : Function.Injective (delta H) := by
  intro x y he
  exact funext fun i ↦ mul_right_cancel₀ (root_ne' H i) (congrFun he i)
where
  root_ne' (H : Seed C R) (i : R.Positive) : R.rootVal H.t i ≠ 0 :=
    fun h ↦ H.regular (.inl (Set.mem_iUnion.mpr ⟨i,h⟩))

theorem delta_surj (H : Seed C R) : Function.Surjective (delta H) := by
  intro y
  refine ⟨fun i ↦ y i / R.rootVal H.t i,funext fun i ↦ div_mul_cancel₀ _ ?_⟩
  exact fun h ↦ H.regular (.inl (Set.mem_iUnion.mpr ⟨i,h⟩))

theorem plus_bracket (x : Pos R) : bracket H H.t (P.plus x) = P.minus (delta H x) := by
  have he : bracket H H.t (P.sum x) = P.sum (delta H x) := by
    change bracket H H.t (∑ i, x i • P.e i) = ∑ i, (x i * R.rootVal H.t i) • P.e i
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.map_smul_of_tower,(P.acts i).bracket_eq,mul_smul]
    exact congrArg (x i • ·) (IsScalarTower.algebraMap_smul ℂ (R.rootVal H.t i) (P.e i))
  have he' (X : Module.End ℂ V) : bracket H H.t (C.theta X) = -C.theta (bracket H H.t X) := by
    change C.theta X * gen H H.t - gen H H.t * C.theta X =
      -C.theta (X * gen H H.t - gen H H.t * X)
    rw [map_sub,C.theta_mul,C.theta_mul,gen_theta,mul_neg,neg_mul,neg_sub_neg,neg_sub]
  rw [plus_apply,map_add,he',he,minus_apply,sub_eq_add_neg]

theorem plus_independent {x : Pos R} (z : central H) (h : P.plus x + z.val = 0) :
    x = 0 ∧ z = 0 := by
  have he := congrArg (bracket H H.t) h
  rw [map_add,z.property.2.2,add_zero,plus_bracket,map_zero] at he
  have hx : x = 0 := delta_inj H (by
    rw [show delta H 0 = 0 from by ext; simp [delta]]
    exact (P.independent (delta H x) 0 (by simp [he])).1)
  rw [hx,map_zero,zero_add] at h
  exact ⟨hx,Subtype.ext h⟩

theorem split_compact [FiniteDimensional ℂ V] (hs : Small C R)
    (hA : A ∈ real C) (ht : C.theta A = A) :
    ∃ x, ∃ z : central H, P.plus x + z.val = A := by
  obtain ⟨x,v,h⟩ := P.split hs (bracket_mem H hA ht)
  obtain ⟨y,rfl⟩ := delta_surj H x
  have he : bracket H H.t (A - P.plus y) = gen H v := by
    rw [map_sub,plus_bracket,← h,add_sub_cancel_left]
  have hv := bracket_gen H H.t v _ he
  rw [hv,map_zero] at he
  refine ⟨y,⟨A - P.plus y,(real C).sub_mem hA (P.plus_mem y).1,?_,he⟩,?_⟩
  · rw [map_sub,ht,(P.plus_mem y).2]
  · exact add_sub_cancel _ _

end Positive
end BMSZ.Analysis.Polar.Lie
