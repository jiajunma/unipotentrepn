import CombUnipotent.Howe.SheetDensity

/-!
# Compact subspaces and intertwiners on the two sheets

The real compact form detects both stable subspaces and equivariance.
We do not require continuity or a direct sum decomposition of a module.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable {r : G →* Module.End ℂ X} {t : G →* Module.End ℂ Y}

def compactProduct (r : G →* Module.End ℂ X) (t : G →* Module.End ℂ Y) :
    G →* Module.End ℂ (X × Y) where
  toFun g := (r g).prodMap (t g)
  map_one' := by rw [map_one,map_one,LinearMap.prodMap_one]
  map_mul' g h := by rw [map_mul,map_mul]; rfl

theorem Rational.product (hr : Rational s r) (ht : Rational s t) :
    Rational s (compactProduct r t) := by
  rintro ⟨x,y⟩
  obtain ⟨_,_,ha,hb,he⟩ := hr x
  obtain ⟨_,_,hc,hd,hf⟩ := ht y
  let i := LinearMap.inl ℂ X Y
  let j := LinearMap.inr ℂ X Y
  refine ⟨_,_,(ha.post i).add (hc.post j),(hb.post i).add (hd.post j),fun g ↦ ?_⟩
  apply Prod.ext
  · simpa [i,j,compactProduct] using he g
  · simpa [i,j,compactProduct] using hf g

theorem Rational.restrict (hr : Rational s r) {U : Submodule ℂ X}
    (hu : ∀ g x, x ∈ U → r g x ∈ U) : Rational s (restrictAction r U hu) := by
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  intro x
  obtain ⟨_,_,ha,hb,he⟩ := hr x.val
  refine ⟨_,_,ha.post p,hb.post p,fun g ↦ ?_⟩
  have h := congrArg p (he g)
  rw [map_smul,show p (r g x.val) = restrictAction r U hu g x from
    DFunLike.congr_fun hp (restrictAction r U hu g x),map_add,map_smul] at h
  exact h

variable [FiniteDimensional ℂ V]

theorem Rational.stable (hr : Rational s r) (hs : Sheet s) {U : Submodule ℂ X}
    (hu : ∀ k : s.realCompact, ∀ x ∈ U, r k.val x ∈ U) :
    ∀ g x, x ∈ U → r g x ∈ U := by
  intro g x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro l hl
  exact (hr.coefficient x l).dense hs
    (fun k ↦ (U.mem_dualAnnihilator l).mp hl _ (hu k x hx)) g

theorem Rational.intertwines (hr : Rational s r) (ht : Rational s t)
    (hs : Sheet s) (f : X →ₗ[ℂ] Y)
    (hf : ∀ k : s.realCompact, ∀ x, f (r k.val x) = t k.val (f x)) :
    ∀ g x, f (r g x) = t g (f x) := by
  intro g x
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub]
  apply ((hr.coefficient x (l.comp f)).sub (ht.coefficient (f x) l)).dense hs _ g
  intro k
  simp only [LinearMap.comp_apply,hf k,sub_self]

end BMSZ.AC
