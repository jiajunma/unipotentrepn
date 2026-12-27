import CombUnipotent.Fock.CovariantCartan

/-! # The common two torus directions and the signed noncompact direction -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

variable {I J : Type} [DecidableEq I] [DecidableEq J]

/-- Contract one pair in a positive copy of the Hermitian plane. -/
theorem contraction (i : I) (x : Degrees I) (u : Degrees J) :
    annihilate (.inl i,true) (annihilate (.inl i,false) (mon x u)) =
      coeff x i • mon (lower x i) u := by
  change annihilate _ (annihilate _ (vec (x,u))) = _
  rw [annihilate_vec,map_smul,annihilate_vec,smul_smul]
  simp [coeff,degree,pick,dec,adjust,modify,vec,lower]

/-- Create one pair in a negative copy. -/
theorem creation (j : J) (x : Degrees I) (u : Degrees J) :
    create (.inr j,false) (create (.inr j,true) (mon x u)) = mon x (raise u j) := by
  change create _ (create _ (vec (x,u))) = _
  rw [create_vec,create_vec]
  simp [inc,adjust,modify,vec,raise]

variable [Fintype I] [Fintype J]

/-- One compact direction, with the second generator negated. The
negative copies carry the opposite polarization in both coordinates. -/
def compact (R : ∀ i : Site I J, RankOne i) (e : Bool) : Module.End ℂ (Poly I J) :=
  (∑ i : I, (R (.inl i,e)).cartan) - ∑ j : J, (R (.inr j,e)).cartan

theorem compact_eq (R : ∀ i : Site I J, RankOne i) (e : Bool) :
    compact R e = torus (pick e) := by
  apply vec_ext
  intro w
  unfold compact
  rw [LinearMap.sub_apply]
  simp only [LinearMap.sum_apply,RankOne.cartan_vec,← Finset.sum_smul,← sub_smul]
  unfold torus vec
  rw [on_mon]
  congr 1
  simp only [weight,degree,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

/-- Covariance with the first creation and annihilation operators,
plus the Lie bracket with the first compact generator. The scalings
a,b permit independent normalizations on the two polarizations. -/
structure Direction (I J : Type) [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    (a b : ℂ) where
  R : ∀ i : Site I J, RankOne i
  L : Module.End ℂ (Poly I J)
  pos_create : ∀ i v, L (create (.inl i,false) v) =
    create (.inl i,false) (L v) + a • annihilate (.inl i,true) v
  pos_annihilate : ∀ i v, L (annihilate (.inl i,false) v) = annihilate (.inl i,false) (L v)
  neg_create : ∀ j v, L (create (.inr j,false) v) = create (.inr j,false) (L v)
  neg_annihilate : ∀ j v, L (annihilate (.inr j,false) v) =
    annihilate (.inr j,false) (L v) - b • create (.inr j,true) v
  bracket : ∀ v, L (compact R false v) - compact R false (L v) = L v

namespace Direction
variable {a b : ℂ} (D : Direction I J a b)

theorem positive (i : I) (x : Degrees I) (u : Degrees J) :
    D.L ((D.R (.inl i,false)).cartan (mon x u)) -
      (D.R (.inl i,false)).cartan (D.L (mon x u)) =
      a • coeff x i • mon (lower x i) u := by
  rw [RankOne.cartan_number,LinearMap.add_apply,LinearMap.add_apply,comp_apply,comp_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,id_apply,id_apply,map_add,map_smul,
    D.pos_create,D.pos_annihilate,contraction]
  abel

theorem negative (j : J) (x : Degrees I) (u : Degrees J) :
    D.L ((D.R (.inr j,false)).cartan (mon x u)) -
      (D.R (.inr j,false)).cartan (D.L (mon x u)) =
      -(b • mon x (raise u j)) := by
  rw [RankOne.cartan_number,LinearMap.add_apply,LinearMap.add_apply,comp_apply,comp_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,id_apply,id_apply,map_add,map_smul,
    D.neg_create,D.neg_annihilate,map_sub,map_smul,creation]
  abel

/-- Covariance forces the entire operator, including its scalar part. -/
theorem root_eq : D.L = root a b := by
  apply ext_mon
  intro x u
  rw [← D.bracket (mon x u),root,on_mon]
  simp only [compact,LinearMap.sub_apply,LinearMap.sum_apply,map_sub,map_sum]
  rw [sub_sub_sub_comm,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  simp only [D.positive,D.negative,Finset.sum_neg_distrib,← Finset.smul_sum,sub_neg_eq_add]

end Direction

end BMSZ.UnitaryFock.Covariant
