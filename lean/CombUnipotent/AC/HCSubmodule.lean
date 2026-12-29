import CombUnipotent.AC.HCSequence

/-! # Harish-Chandra action on an arbitrary simultaneous invariant subspace -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}

variable {U : Submodule ℂ X} (h : M.Invariant U)

def subK : G →* Module.End ℂ U where
  toFun g := (M.K g).restrict (h.1 g)
  map_one' := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (map_one M.K) x.val)
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (map_mul M.K g k) x.val)

def subD : Q.g →ₗ[ℂ] Module.End ℂ U where
  toFun a := (M.D a).restrict (h.2 a)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (map_add M.D a b) x.val)
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (map_smul M.D c a) x.val)

/-- A linear retraction lets us use the ambient polynomial expansion and
extend each scalar test. It need not commute with either action. -/
def sub : HC s U where
  K := subK h
  D := subD h
  lie a b := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (M.lie a b) x.val)
  cov g a x := Subtype.ext (M.cov g a x.val)
  reg := by
    obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr U.subtype_injective)
    intro x
    obtain ⟨A,B,hA,hB,he⟩ := M.reg x.val
    refine ⟨_,_,hA.post p,hB.post p,fun g ↦ ?_⟩
    have eq := congrArg p (he g)
    rw [map_smul,show p (M.K g x.val) = subK h g x from
      DFunLike.congr_fun hp (subK h g x),map_add,map_smul] at eq
    exact eq
  diff := by
    intro a
    obtain ⟨c,hc,ht,hr,hd⟩ := M.diff a
    obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr U.subtype_injective)
    have eq (x : U) : p x.val = x := DFunLike.congr_fun hp x
    refine ⟨c,hc,ht,hr,fun x f ↦ ?_⟩
    have e := hd x.val (f.comp p)
    change HasDerivAt (fun z ↦ f (p (subK h (c z) x).val))
      (f (p (subD h ⟨a.val,(Q.mem_k.mp a.prop).1⟩ x).val)) 0 at e
    simp only [eq] at e
    exact e

theorem inclusion : Respects (sub h) M U.subtype :=
  ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

end BMSZ.AC.HC
