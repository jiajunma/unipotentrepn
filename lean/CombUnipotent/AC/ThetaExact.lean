import CombUnipotent.AC.ThetaMap

/-! # Right exactness on the original modules before any rank localization -/

noncomputable section

namespace BMSZ.AC.Commutative
open Module Analysis.SectionTen.Moment
open scoped Classical TensorProduct

variable {R S G H A M N L : Type} [CommRing R] [CommRing S]
  [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
  {a : G → A → A} {u : G → M →+ M} {v : G → N →+ N} {w : G → L →+ L}
  {f : M →ₗ[R] N} {k : N →ₗ[R] L}
  (hf : ∀ g x, f (u g x) = v g (f x)) (hk : ∀ g x, k (v g x) = w g (k x))

include hk in
theorem lift_diagonal (ho : Function.Surjective k) :
    diagonal R S a w ≤ (diagonal R S a v).map (tensorMap S A k) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,x,z,rfl⟩
  obtain ⟨y,rfl⟩ := ho z
  exact ⟨_,Submodule.subset_span ⟨g,x,y,rfl⟩,by
    rw [map_sub,tensorMap_tmul,tensorMap_tmul,hk]⟩

/-- The diagonal error lifts by surjectivity, even before using an averaging argument. -/
theorem transfer_exact (he : Function.Exact f k) (ho : Function.Surjective k) :
    Function.Exact (transfer S a hf) (transfer S a hk) := by
  have ht : Function.Exact (tensorMap S A f) (tensorMap S A k) :=
    lTensor_exact A he ho
  intro z
  constructor
  · obtain ⟨x,rfl⟩ := (diagonal R S a v).mkQ_surjective z
    rw [transfer_mk]
    intro h
    obtain ⟨y,hy,hy'⟩ := lift_diagonal hk ho ((Submodule.Quotient.mk_eq_zero _).mp h)
    obtain ⟨m,hm⟩ := (ht (x-y)).mp (by rw [map_sub,hy',sub_self])
    refine ⟨(diagonal R S a u).mkQ m,?_⟩
    rw [transfer_mk,hm,map_sub,show (diagonal R S a v).mkQ y = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr hy,sub_zero]
  rintro ⟨t,rfl⟩
  obtain ⟨x,rfl⟩ := (diagonal R S a u).mkQ_surjective t
  rw [transfer_mk,transfer_mk,(ht _).mpr ⟨x,rfl⟩,map_zero]

end BMSZ.AC.Commutative
