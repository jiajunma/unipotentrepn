import CombUnipotent.AC.Geometry
import CombUnipotent.Homogeneous.Regular
import CombUnipotent.Analysis.IntegralCycleReflectionFibre

/-! # The coordinate algebra of a classical compact cover

Use finitely many linear coordinates, the vacuum and the inverse vacuum.
A complex point of their algebra is a group element, on either sheet.
-/

noncomputable section
namespace BMSZ.AC.CoverRing
open Module Analysis.SectionTen.Moment OrbitFibre Cycle ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Group G] {Q : ClassicalSpace V} (s : Cover G Q)

abbrev Index (V : Type) [AddCommGroup V] [Module ℂ V] :=
  Fin (finrank ℂ (Module.End ℂ V)) ⊕ Bool

def generator : Index V → G → ℂ :=
  Sum.elim (fun i g ↦ (finBasis ℂ (Module.End ℂ V)).coord i (s.rep g).toLinearMap)
    (fun b g ↦ if b then s.vacuum g else s.vacuum g⁻¹)

def ring : Subalgebra ℂ (G → ℂ) := Algebra.adjoin ℂ (Set.range (generator s))

theorem finite : Algebra.FiniteType ℂ (ring s) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

def coord (i : Index V) : ring s :=
  ⟨generator s i, Algebra.subset_adjoin (Set.mem_range_self i)⟩

def atPoint (g : G) : ring s →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) g).comp (ring s).val

theorem atPoint_apply (g : G) (f : ring s) : atPoint s g f = f.val g := rfl

theorem linear_mem (l : Coordinate V) :
    (fun g ↦ l (s.rep g).toLinearMap) ∈ ring s := by
  let b := finBasis ℂ (Module.End ℂ V)
  let x := ∑ i, l (b i) • coord s (.inl i)
  suffices e : x.val = fun g ↦ l (s.rep g).toLinearMap from e ▸ x.property
  funext g
  change atPoint s g x = _
  dsimp only [x]
  rw [map_sum]
  have he := congrArg l (b.sum_repr (s.rep g).toLinearMap)
  rw [map_sum] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro i _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

def entry : Coordinate V →ₗ[ℂ] ring s where
  toFun l := ⟨_,linear_mem s l⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def polynomial (p : Poly V) : ring s :=
  MvPolynomial.aeval (entry s) p

theorem matrix (η : ring s →ₐ[ℂ] ℂ) :
    ∃ T : Module.End ℂ V, ∀ l : Coordinate V, η (entry s l) = l T := by
  obtain ⟨T,hT⟩ := (Module.evalEquiv ℂ (Module.End ℂ V)).surjective
    (η.toLinearMap.comp (entry s))
  exact ⟨T,fun l ↦ (LinearMap.congr_fun hT l).symm⟩

variable {s} {η : ring s →ₐ[ℂ] ℂ} {T : Module.End ℂ V}
  (hT : ∀ l : Coordinate V, η (entry s l) = l T)

include hT

theorem isometry (x y : V) : Q.B (T x) (T y) = Q.B x y := by
  let b := finBasis ℂ V
  let u (i) := (b.coord i).comp (LinearMap.applyₗ x : Module.End ℂ V →ₗ[ℂ] V)
  let v (i) := (Q.B (b i)).comp (LinearMap.applyₗ y : Module.End ℂ V →ₗ[ℂ] V)
  have exp (A : Module.End ℂ V) : ∑ i, u i A * v i A = Q.B (A x) (A y) := by
    have h := congrArg (fun z ↦ Q.B z (A y)) (b.sum_repr (A x))
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
    exact h
  have H : ∑ i, entry s (u i) * entry s (v i) = algebraMap ℂ (ring s) (Q.B x y) := by
    apply Subtype.ext
    funext g
    change atPoint s g (∑ i, entry s (u i) * entry s (v i)) =
      atPoint s g (algebraMap ℂ (ring s) (Q.B x y))
    rw [map_sum,AlgHom.commutes]
    simp_rw [map_mul]
    exact (exp (s.rep g).toLinearMap).trans ((s.compact g).1 x y)
  have he := congrArg η H
  rw [map_sum,AlgHom.commutes] at he
  simp_rw [map_mul,hT] at he
  exact (exp T).symm.trans he

theorem compact : ∃ e ∈ Q.complexK, e.toLinearMap = T := by
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    apply Q.nondegenerate.1
    intro y
    rw [← isometry hT x y,hx,map_zero,LinearMap.zero_apply]
  let e := LinearEquiv.ofBijective T ⟨hi,LinearMap.surjective_of_injective hi⟩
  refine ⟨e,⟨isometry hT,fun x ↦ ?_⟩,rfl⟩
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  let u : Coordinate V := (l.comp Q.L).comp (LinearMap.applyₗ x)
  let v : Coordinate V := l.comp (LinearMap.applyₗ (Q.L x))
  have h : entry s u = entry s v := by
    apply Subtype.ext
    funext g
    exact congrArg l ((s.compact g).2 x)
  rw [map_sub,sub_eq_zero]
  change u T = v T
  rw [← hT,← hT,h]


theorem polynomial_eval (p : Poly V) : η (polynomial s p) = ev T p := by
  unfold polynomial ev
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q h k => rw [map_add,map_add,h,k,map_add]
  | mul_X p i h =>
    rw [map_mul,map_mul,h,map_mul,MvPolynomial.aeval_X,MvPolynomial.eval_X,hT]

omit hT

theorem polynomial_apply (s : Cover G Q) (g : G) (p : Poly V) :
    atPoint s g (polynomial s p) = ev (s.rep g).toLinearMap p :=
  polynomial_eval (fun _ ↦ rfl) p

theorem character_ext {g : G}
    (hr : ∀ l : Coordinate V, η (entry s l) = l (s.rep g).toLinearMap)
    (hv : η (coord s (.inr true)) = s.vacuum g) : η = atPoint s g := by
  refine AlgHom.adjoin_ext ?_
  rintro _ ⟨i,rfl⟩
  change η (coord s i) = generator s i g
  rcases i with i | (_ | _)
  · exact hr ((finBasis ℂ (Module.End ℂ V)).coord i)
  · have he : coord s (.inr true) * coord s (.inr false) = 1 := by
      apply Subtype.ext
      funext k
      change s.vacuum k * s.vacuum k⁻¹ = 1
      rw [← map_mul,mul_inv_cancel,map_one]
    have h₁ : s.vacuum g * s.vacuum g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    have h₂ := congrArg η he
    rw [map_mul,hv,map_one] at h₂
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h₁) (h₂.trans h₁.symm)
  · exact hv

theorem character (hs : ClassicalCover s) (η : ring s →ₐ[ℂ] ℂ) :
    ∃ g, η = atPoint s g := by
  obtain ⟨T,hT⟩ := matrix s η
  obtain ⟨e,he,rfl⟩ := compact hT
  obtain ⟨g,rfl⟩ := s.onto _ he
  rcases hs.sheets with ⟨p,hp⟩ | ⟨c,hc,hv,_⟩
  · have eq : coord s (.inr true) = polynomial s p := by
      apply Subtype.ext
      funext k
      exact (hp k).symm.trans (polynomial_apply s k p).symm
    exact ⟨g,character_ext hT (by rw [eq,polynomial_eval hT,hp])⟩
  obtain ⟨p,hp⟩ := hs.square
  have eq : coord s (.inr true) ^ 2 = polynomial s p := by
    apply Subtype.ext
    funext k
    exact (hp k).symm.trans (polynomial_apply s k p).symm
  have sq := congrArg η eq
  rw [map_pow,polynomial_eval hT,hp] at sq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with hh|hh
  · exact ⟨g,character_ext hT hh⟩
  · refine ⟨c*g,character_ext (fun l ↦ ?_) ?_⟩
    · rw [map_mul,hc,one_mul,hT]
    · rw [map_mul,hv,neg_one_mul,hh]

variable (s)
variable {X : Type} [AddCommGroup X] [Module ℂ X]

theorem coeff {f : (Coordinate V → ℂ) → X} (hf : Regular.Expression f) (l : Dual ℂ X) :
    (fun g ↦ l (f (Infinitesimal.point (s.rep g).toLinearMap))) ∈ ring s := by
  induction hf with
  | pure p x =>
    simp only [map_smul,smul_eq_mul]
    have hp : (fun g ↦ MvPolynomial.eval (Infinitesimal.point (s.rep g).toLinearMap) p) ∈ ring s := by
      have h : (polynomial s p).val = fun g ↦ ev (s.rep g).toLinearMap p :=
        funext (fun g ↦ polynomial_apply s g p)
      rw [show (fun g ↦ MvPolynomial.eval (Infinitesimal.point (s.rep g).toLinearMap) p) =
        (polynomial s p).val from h.symm]
      exact (polynomial s p).property
    exact (ring s).mul_mem hp ((ring s).algebraMap_mem (l x))
  | add _ _ h k =>
    simp only [map_add]
    exact (ring s).add_mem h k

theorem rational {k : G → Module.End ℂ X} (hr : Rational s k) (x : X) (l : Dual ℂ X) :
    (fun g ↦ l (k g x)) ∈ ring s := by
  obtain ⟨A,B,ha,hb,he⟩ := hr x
  have h : (fun g ↦ l (k g x)) = fun g ↦
      s.vacuum g⁻¹ * l (A (Infinitesimal.point (s.rep g).toLinearMap)) +
      l (B (Infinitesimal.point (s.rep g).toLinearMap)) := by
    funext g
    have hi := congrArg l (he g)
    rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul] at hi
    have e : s.vacuum g⁻¹ * s.vacuum g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    rw [← one_mul (l (k g x)),← e]
    rw [mul_assoc,hi,mul_add,← mul_assoc _ _ (l _),e,one_mul]
  rw [h]
  exact (ring s).add_mem ((ring s).mul_mem (coord s (.inr false)).property (coeff s ha l))
    (coeff s hb l)

/-- Use freely all linear coordinates and both vacuum coordinates of the
stabilizer representation model. They generate the same ring. -/
theorem all_coordinates : ring s = Algebra.adjoin ℂ
    (Set.range fun i ↦ fun g ↦ Stabilizer.coordinates s g i) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    apply Algebra.subset_adjoin
    rcases i with i|b
    · exact ⟨.inl ((finBasis ℂ (Module.End ℂ V)).coord i),rfl⟩
    exact ⟨.inr b,rfl⟩
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  rcases i with l|b
  · exact linear_mem s l
  exact (coord s (.inr b)).property

/-- Complex points are precisely the elements of the original cover, even
when the vector space has dimension zero. -/
theorem points_bijective (hs : ClassicalCover s) : Function.Bijective (atPoint s) := by
  constructor
  · intro g h he
    apply hs.faithful
    refine Prod.ext ?_ ?_
    · have eq : (s.rep g).toLinearMap = (s.rep h).toLinearMap := by
        apply sub_eq_zero.mp
        apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
        intro l
        rw [map_sub,sub_eq_zero]
        exact DFunLike.congr_fun he (entry s l)
      exact LinearEquiv.ext (LinearMap.congr_fun eq)
    exact DFunLike.congr_fun he (coord s (.inr true))
  intro η
  obtain ⟨g,hg⟩ := character hs η
  exact ⟨g,hg.symm⟩

end BMSZ.AC.CoverRing
