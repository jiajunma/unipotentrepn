import CombUnipotent.Homogeneous.KernelPartner

/-! # Cancellation of the two intermediate vacuum characters -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}
  {A : AC.Generator s ys} {B : AC.Generator (dualCover t) xs}
  {v : AC.KGroup (dualCover t) xs}
  {L : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs}

open Stabilizer

variable {U K : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Group K]
  {R : ClassicalSpace U} {r : Cover K R}
  {zs : DualPart} {l : (orbitRanks R zs).points} {g : U →ₗ[ℂ] W}
  (hd : P.IsHoweDual C)
  (hf : f ∈ AC.incident P C A.base j) (hg : g ∈ AC.incident R P j l)
  (ho : Function.Surjective f ∨ Function.Surjective g)

variable (h : JointQuotient A j f B)

omit [FiniteDimensional ℂ W] in
theorem dual_vacuum_cancels (t : Cover H P) (k : H) :
    (dualCover t).vacuum k * t.vacuum k = 1 := by
  change t.vacuum k⁻¹ * t.vacuum k = 1
  rw [← map_mul,inv_mul_cancel,map_one]

include hd hf hg ho h

theorem kernel_action
    (k : groupAt (dualCover t) (orbitRanks P xs) B.base)
    (hk : k.val ∈ (dualCover t).stabilizer g) (y : B.space) :
    B.action k y = t.vacuum k.val • y := by
  obtain ⟨hb,q,hq,_,hq'⟩ := h
  subst j
  obtain ⟨x,rfl⟩ := hq y
  have he := hq' k 1 (kernel_partner hd hf hg ho s hk) x
  rw [map_one,Subgroup.coe_one,map_one,mul_one] at he
  exact he

theorem kernel_twisted_action
    (k : groupAt (dualCover t) (orbitRanks P xs) B.base)
    (hk : k.val ∈ (dualCover t).stabilizer g) (y : B.space) :
    (dualCover t).vacuum k.val • B.action k y = y := by
  rw [kernel_action hd hf hg ho h k hk,← mul_smul,dual_vacuum_cancels,one_smul]

theorem second_relations : AC.relations B g = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,y,rfl⟩
  rw [kernel_twisted_action hd hf hg ho h k hk,sub_self]
  exact Submodule.zero_mem _

end BMSZ.Homogeneous
