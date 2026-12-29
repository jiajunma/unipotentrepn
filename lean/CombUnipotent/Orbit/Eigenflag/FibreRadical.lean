import CombUnipotent.Orbit.Eigenflag.SplitCompletion
import CombUnipotent.AC.OrbitNullstellensatz

/-! # The radical determined by the actual points of a fibre -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {I : Ideal A}
  {ι : Type*} {x : ι → A →ₐ[k] k}

theorem point_maximal (p : A →ₐ[k] k) : (RingHom.ker p.toRingHom).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  exact fun a ↦ ⟨algebraMap k A a,p.commutes a⟩

theorem points_comaximal (hi : Function.Injective x) :
    Pairwise (fun i j ↦ IsCoprime (RingHom.ker (x i).toRingHom)
      (RingHom.ker (x j).toRingHom)) := by
  intro i j hij
  have hi' := point_maximal (x i)
  have hj := point_maximal (x j)
  apply Ideal.isCoprime_of_isMaximal
  intro he
  apply hij
  apply hi
  ext b
  have h : b - algebraMap k A (x i b) ∈ RingHom.ker (x i).toRingHom := by
    change x i _ = 0
    rw [map_sub,AlgHom.commutes,show algebraMap k k (x i b) = x i b from rfl,sub_self]
  rw [he,RingHom.mem_ker] at h
  change x j _ = 0 at h
  rw [map_sub,AlgHom.commutes] at h
  exact (sub_eq_zero.mp h).symm

/-- The list x is exhaustive as a set of points. There is no
reducedness requirement on the ideal defining the fibre. -/
theorem fibre_radical [IsAlgClosed k] [Algebra.FiniteType k A]
    (hx : ∀ p : A →ₐ[k] k, I ≤ RingHom.ker p.toRingHom ↔ ∃ i, x i = p) :
    I.radical = ⨅ i, RingHom.ker (x i).toRingHom := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  rw [Ideal.radical_eq_jacobson]
  apply le_antisymm
  · apply le_iInf
    intro i
    exact sInf_le ⟨(hx _).mpr ⟨i,rfl⟩,point_maximal _⟩
  · apply le_sInf
    rintro J ⟨hle,hmax⟩
    obtain ⟨p,rfl⟩ := BMSZ.AC.Orbit.point_of_maximal (k := k) J hmax
    obtain ⟨i,rfl⟩ := (hx p).mp hle
    exact iInf_le _ i

end BMSZ.Orbit.Eigenflag
