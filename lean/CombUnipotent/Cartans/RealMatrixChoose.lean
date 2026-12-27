import CombUnipotent.Cartans.RealMatrixRegular
import CombUnipotent.Cartans.RealMatrixGeneric

/-! # A simple element with the centralizer of the whole theta-stable family -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {U I : Type} [AddCommGroup U] [Module ℝ U] [Fintype I]

theorem separable (X : End ℂ V) (f : I → ℂ) (hf : Function.Injective f)
    (he : ∀ i, X.HasEigenvalue (f i)) (hc : Fintype.card I = finrank ℂ V) :
    X.charpoly.Separable := by
  let b : I → X.charpoly.roots.toFinset := fun i ↦ ⟨f i,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots X.charpoly_monic.ne_zero).mpr
      ((hasEigenvalue_iff_isRoot_charpoly _ _).mp (he i)))⟩
  have hb := Fintype.card_le_of_injective b (fun _ _ h ↦ hf (congrArg Subtype.val h))
  rw [Fintype.card_coe,hc,← X.charpoly_natDegree,
    (IsAlgClosed.splits X.charpoly).natDegree_eq_card_roots] at hb
  exact (Polynomial.nodup_roots_iff_of_splits X.charpoly_monic.ne_zero
    (IsAlgClosed.splits X.charpoly)).mp
      (Multiset.toFinset_card_eq_card_iff_nodup.mp ((Multiset.toFinset_card_le _).antisymm hb))

theorem scalar_on_line {X Y : End ℂ V} (h : X.charpoly.Separable)
    (hc : Commute X Y) {μ : ℂ} {x : V} (he : X.HasEigenvector μ x) :
    ∃ c : ℂ, Y x = c • x := by
  apply proportional h he
  have hh : X (Y x) = Y (X x) := DFunLike.congr_fun hc.eq x
  rw [hh,HasEigenvector.apply_eq_smul he,map_smul]

theorem commutative {X Y Z : End ℂ V} (h : X.charpoly.Separable)
    (hy : Commute X Y) (hz : Commute X Z) : Commute Y Z := by
  choose v hv using fun i : X.Eigenvalues ↦
    HasEigenvalue.exists_hasEigenvector (f := X) i.property
  obtain ⟨b,hb⟩ := eigenbasis X h v hv
  apply b.ext
  intro i
  obtain ⟨a,ha⟩ := scalar_on_line h hy (hv i)
  obtain ⟨c,hc⟩ := scalar_on_line h hz (hv i)
  change Y (Z (b i)) = Z (Y (b i))
  rw [congrFun hb i,ha,hc,map_smul,map_smul,ha,hc,smul_comm]

/-- The natural representation has a full list of distinct weights.
We only require that the listed values occur pointwise. -/
structure Family (C : ClassicalSpace V) (U I : Type)
    [AddCommGroup U] [Module ℝ U] [Fintype I] where
  op : U → End ℂ V
  skew : ∀ u, op u ∈ C.g
  real : ∀ u, C.IsReal (op u)
  abelian : ∀ u v, Commute (op u) (op v)
  stable : ∀ u, ∃ v, C.theta (op u) = op v
  weight : I → U →ₗ[ℝ] ℂ
  distinct : Function.Injective weight
  occurs : ∀ u i, (op u).HasEigenvalue (weight i u)
  size : Fintype.card I = finrank ℂ V

variable {C : ClassicalSpace V} (F : Family C U I)

theorem Family.choose :
    ∃ R : Element C, (∃ u, F.op u = R.op) ∧
      ∀ Y : End ℂ V, Commute R.op Y ↔ ∀ v, Commute (F.op v) Y := by
  obtain ⟨u,hu⟩ := generic F.weight F.distinct
  obtain ⟨v,hv⟩ := F.stable u
  have hs := separable (F.op u) _ hu (F.occurs u) F.size
  refine ⟨⟨F.op u,F.skew u,F.real u,by rw [hv]; exact F.abelian _ _,hs⟩,⟨u,rfl⟩,
    fun Y ↦ ⟨fun h w ↦ ?_,fun h ↦ h u⟩⟩
  exact commutative hs (F.abelian u w) h

end BMSZ.Counting.RealMatrix.Regular
