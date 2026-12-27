import CombUnipotent.Analysis.IntegralThetaRadical
import CombUnipotent.Analysis.IntegralFockTensor
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The Fock degree and the two quadratic symbols -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module TensorProduct
open scoped Classical TensorProduct

variable {V W X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Layers V X} {T : Layers W Y}
  {ι Z : Type*} [AddCommGroup Z] [Module ℂ Z]

open MvPolynomial

abbrev Pol (ι : Type*) := MvPolynomial ι ℂ
abbrev Slot (ι : Type*) (d : ℕ) := homogeneousSubmodule ι ℂ d

def part (d : ℕ) : Pol ι →ₗ[ℂ] Slot ι d :=
  (homogeneousComponent d).codRestrict _ (homogeneousComponent_mem d)

theorem decompose (p : Pol ι) :
    (∑ d ∈ Finset.range (p.totalDegree+1), (part d p).val) = p := sum_homogeneousComponent p

theorem degree_le {p : Pol ι} {d : ℕ} (h : IsHomogeneous p d) : p.totalDegree ≤ d := by
  by_cases hp : p = 0
  · simp [hp]
  exact (h.totalDegree hp).le

theorem slot_degree {d : ℕ} (p : Slot ι d) : p.val.totalDegree ≤ d :=
  degree_le ((mem_homogeneousSubmodule _ _).mp p.property)

theorem finite_components (f : ∀ d, Slot ι d →ₗ[ℂ] Z) (p : Pol ι) :
    Function.HasFiniteSupport (fun d ↦ f d (part d p)) := by
  refine (Finset.range (p.totalDegree+1)).finite_toSet.subset fun d h ↦ ?_
  rw [Finset.mem_coe,Finset.mem_range]
  by_contra hn
  have he : part d p = 0 := Subtype.ext (homogeneousComponent_eq_zero d p (by omega))
  exact h (by simp only [he,map_zero])

def combine (f : ∀ d, Slot ι d →ₗ[ℂ] Z) : Pol ι →ₗ[ℂ] Z where
  toFun p := ∑ᶠ d, f d (part d p)
  map_add' p q := by simp only [map_add]; exact finsum_add_distrib (finite_components f p) (finite_components f q)
  map_smul' c p := by simp only [map_smul,RingHom.id_apply,smul_finsum]

theorem combine_slot (f : ∀ d, Slot ι d →ₗ[ℂ] Z) (d : ℕ) (p : Slot ι d) :
    combine f p.val = f d p := by
  change (∑ᶠ i, f i (part i p.val)) = _
  rw [finsum_eq_single _ d]
  · congr 1
    exact Subtype.ext ((homogeneousComponent_of_mem p.property).trans (ite_eq_left rfl))
  intro i hi
  have he : part i p.val = 0 :=
    Subtype.ext ((homogeneousComponent_of_mem p.property).trans (ite_eq_right hi))
  rw [he,map_zero]

theorem homogeneous_ext {f g : Pol ι →ₗ[ℂ] Z}
    (h : ∀ d (p : Slot ι d), f p.val = g p.val) : f = g := by
  apply LinearMap.ext
  intro p
  rw [← decompose p,map_sum,map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ h d _

theorem term_ext {f g : F.Gr →ₗ[ℂ] Z}
    (h : ∀ n (x : F.space n), f (F.term n x) = g (F.term n x)) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  obtain ⟨n,hn⟩ := z.property.2
  rw [F.expand z n hn,map_sum,map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ h m _

theorem quadratic_degree [Fintype ι] (a : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W))
    (b : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)) (u : Coordinate V) :
    IsHomogeneous (quadratic a b u) 2 := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  exact (isHomogeneous_X ℂ i).mul ((isHomogeneous_X ℂ j).mul (isHomogeneous_C ι _))

structure MomentAction (V ι : Type*) [AddCommGroup V] [Module ℂ V]
    [Algebra (Poly V) (Pol ι)] : Prop where
  scalar : ∀ c : ℂ, algebraMap (Poly V) (Pol ι) (C c) = C c
  homogeneous : ∀ u : Coordinate V, IsHomogeneous (algebraMap (Poly V) (Pol ι) (MvPolynomial.X u)) 2

theorem of_pullback [Fintype ι] [Algebra (Poly V) (Pol ι)]
    (a : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (b : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
    (h : algebraMap (Poly V) (Pol ι) = pullback a b) : MomentAction V ι := by
  constructor
  · intro c
    rw [h]
    exact aeval_C _ c
  · intro u
    rw [h]
    change IsHomogeneous ((aeval (quadratic a b)) (MvPolynomial.X u)) 2
    rw [aeval_X]
    exact quadratic_degree a b u

namespace MomentAction
variable [Algebra (Poly V) (Pol ι)] (h : MomentAction V ι)

include h

theorem scalar_smul (c : ℂ) (p : Pol ι) : (C c : Poly V) • p = c • p := by
  rw [Algebra.smul_def,h.scalar,C_mul']

theorem shift {d : ℕ} (u : Coordinate V) {p : Pol ι} (hp : IsHomogeneous p d) :
    IsHomogeneous (MvPolynomial.X (R := ℂ) u • p) (d+2) := by
  rw [Algebra.smul_def,add_comm d]
  exact (h.homogeneous u).mul hp

end MomentAction
end BMSZ.Analysis.SectionTen.Moment.Fock
