import CombUnipotent.AC.HCSubmodule

/-! # The quotient action and the canonical exact sequence -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}

variable {U : Submodule ℂ X} (h : M.Invariant U)

def quotientK : G →* Module.End ℂ (X ⧸ U) where
  toFun g := U.mapQ U (M.K g) (fun _ hx ↦ h.1 g _ hx)
  map_one' := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective y
    exact congrArg U.mkQ (LinearMap.congr_fun (map_one M.K) x)
  map_mul' g k := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective y
    exact congrArg U.mkQ (LinearMap.congr_fun (map_mul M.K g k) x)

def quotientD : Q.g →ₗ[ℂ] Module.End ℂ (X ⧸ U) where
  toFun a := U.mapQ U (M.D a) (fun _ hx ↦ h.2 a _ hx)
  map_add' a b := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective y
    exact (congrArg U.mkQ (LinearMap.congr_fun (map_add M.D a b) x)).trans
      (map_add U.mkQ _ _)
  map_smul' c a := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective y
    exact (congrArg U.mkQ (LinearMap.congr_fun (map_smul M.D c a) x)).trans
      (map_smul U.mkQ _ _)

/-- The polynomial expressions descend by projection. A coefficient
of the derivative on a coset is tested on any representative. -/
def quotient : HC s (X ⧸ U) where
  K := quotientK h
  D := quotientD h
  lie a b := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective y
    exact (congrArg U.mkQ (LinearMap.congr_fun (M.lie a b) x)).trans (map_sub U.mkQ _ _)
  cov g a y := by
    obtain ⟨x,rfl⟩ := U.mkQ_surjective y
    exact congrArg U.mkQ (M.cov g a x)
  reg := by
    intro y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective y
    obtain ⟨A,B,hA,hB,he⟩ := M.reg x
    refine ⟨_,_,hA.post U.mkQ,hB.post U.mkQ,fun g ↦ ?_⟩
    have eq := congrArg U.mkQ (he g)
    rw [map_smul,map_add,map_smul] at eq
    exact eq
  diff := by
    intro a
    obtain ⟨c,hc,ht,hr,hd⟩ := M.diff a
    refine ⟨c,hc,ht,hr,fun y f ↦ ?_⟩
    obtain ⟨x,rfl⟩ := U.mkQ_surjective y
    exact hd x (f.comp U.mkQ)

theorem projection : Respects M (quotient h) U.mkQ :=
  ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

def canonical : Sequence (sub h) M (quotient h) where
  j := U.subtype
  p := U.mkQ
  left := inclusion h
  right := projection h
  inj := U.subtype_injective
  onto := U.mkQ_surjective
  exact := (Submodule.range_subtype _).trans U.ker_mkQ.symm

end BMSZ.AC.HC
