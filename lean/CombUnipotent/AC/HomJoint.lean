import CombUnipotent.AC.HomOrdinary
import CombUnipotent.Analysis.IntegralFockCoinvariant

/-!
# The center on the joint Lie and compact quotient of the polynomial tensors

Keep all compact relations. The small index of the oscillator action can
be unchanged or reindexed by the negative transpose in a signature basis.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

open Module Howe Howe.JointTest Analysis.SectionTen.Moment Fock IdealTransfer
open Theory Theory.Paper.JAMS.Family Analysis.SectionTen.InductionStep

namespace HomJoint

variable {n N : ℕ} {E X L ι K : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup L] [Module ℂ L]
  {H : ClassicalSpace E} (b : Darboux H (Fin N × Fin n))
  {ρ : E →ₗ[ℂ] End ℂ (Pol ι)} (h : Quantization.CCR H ρ)
  {F : Layers L X} (d : Family.linear.U n →ₐ[ℂ] End ℂ (alg F))
  (θ : Family.linear.U n →ₐ[ℂ] Family.linear.U n)
  (r : K → End ℂ (Pol ι)) (k : K → End ℂ (alg F))

def joint : Fock.Joint F ι (Family.linear.Lie n) K where
  oscillator x := rightMap b h (θ (UniversalEnvelopingAlgebra.ι ℂ x))
  source x := d (UniversalEnvelopingAlgebra.ι ℂ x)
  compact := r
  move := k

def classes : Pol ι →ₗ[ℂ] alg F →ₗ[ℂ] (joint b h d θ r k).Lift :=
  (joint b h d θ r k).value.compl₂ (alg F).subtype

theorem diagonal :
    IdealTransfer.Diagonal (L := Family.linear.Lie n) (W := (weyl h).algebra)
      ((rightAct b h).comp θ) (weyl h).algebra.val d (classes b h d θ r k) :=
  (joint b h d θ r k).lie

theorem spans : Submodule.span ℂ (Set.range
    (fun z : Pol ι × alg F ↦ classes b h d θ r k z.1 z.2)) = ⊤ := by
  apply top_unique
  conv => lhs; rw [← (joint b h d θ r k).spans]
  apply Submodule.span_mono
  rintro _ ⟨p,m,x,rfl⟩
  exact ⟨⟨p,algebraic x⟩,rfl⟩

variable (hr : ∀ t i j, Commute (leftMap b h (generator i j)) (r t))

include hr in
theorem commutes (u : Family.linear.U N) :
    (joint b h d θ r k).Central (leftMap b h u) where
  lie x p := DFunLike.congr_fun
    (show Commute (leftMap b h u) (rightMap b h (θ (UniversalEnvelopingAlgebra.ι ℂ x))) from
      congrArg Subtype.val (commute_actions b h u (θ (UniversalEnvelopingAlgebra.ι ℂ x))).eq).eq p
  compact t p := DFunLike.congr_fun
    (commute_units (leftMap b h) (r t) (fun i j ↦ (hr t i j).symm) u).symm.eq p

def action : Family.linear.U N →ₐ[ℂ] End ℂ (joint b h d θ r k).Lift where
  toFun u := (commutes b h d θ r k hr u).induced
  map_zero' := by
    apply LinearMap.ext_on_range (spans b h d θ r k)
    rintro ⟨p,m⟩
    change classes b h d θ r k (leftMap b h 0 p) m = 0
    rw [map_zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  map_one' := by
    apply LinearMap.ext_on_range (spans b h d θ r k)
    rintro ⟨p,m⟩
    change classes b h d θ r k (leftMap b h 1 p) m = classes b h d θ r k p m
    rw [map_one,one_apply_eq_self]
  map_mul' u v := by
    apply LinearMap.ext_on_range (spans b h d θ r k)
    rintro ⟨p,m⟩
    change classes b h d θ r k (leftMap b h (u*v) p) m =
      classes b h d θ r k (leftMap b h u (leftMap b h v p)) m
    rw [map_mul,mul_apply_eq_comp]
  map_add' u v := by
    apply LinearMap.ext_on_range (spans b h d θ r k)
    rintro ⟨p,m⟩
    change classes b h d θ r k (leftMap b h (u+v) p) m =
      classes b h d θ r k (leftMap b h u p) m + classes b h d θ r k (leftMap b h v p) m
    rw [map_add,LinearMap.add_apply,map_add,LinearMap.add_apply]
  commutes' c := by
    apply LinearMap.ext_on_range (spans b h d θ r k)
    rintro ⟨p,m⟩
    change classes b h d θ r k (leftMap b h (algebraMap ℂ _ c) p) m =
      algebraMap ℂ (End ℂ _) c (classes b h d θ r k p m)
    rw [Algebra.algebraMap_eq_smul_one,map_smul,map_one,LinearMap.smul_apply,one_apply_eq_self,
      map_smul,LinearMap.smul_apply,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,
      one_apply_eq_self]

theorem action_class (u : Family.linear.U N) (p : Pol ι) (m : alg F) :
    action b h d θ r k hr u (classes b h d θ r k p m) =
      classes b h d θ r k (leftMap b h u p) m := rfl

end HomJoint
end BMSZ.AC.TypeA
