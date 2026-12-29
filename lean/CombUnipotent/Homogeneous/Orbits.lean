import CombUnipotent.Homogeneous.Complex
import CombUnipotent.Analysis.IntegralCycleReflectionFibre
import CombUnipotent.Analysis.IntegralCycleOrbitRanks

/-! # Cosets and actual matrix orbits for the entire covering group -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

variable (s : Cover G C) (O : OrbitRanks V xs) (i : O.points)

theorem stabilizer_iff (g : G) :
    g ∈ Stabilizer.groupAt s O i ↔ (s.rep g).conj (O.matrix i) = O.matrix i := by
  constructor
  · intro h
    have hh : s.rep g ∈ Graded.isotropy C (O.matrix i) := h
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.conj_apply_apply,← hh.2.commute,LinearEquiv.apply_symm_apply]
  · intro h
    refine ⟨s.compact g,⟨fun x ↦ ?_,fun x ↦ ?_⟩⟩
    · simp only [ClassicalSpace.S,LinearMap.smul_apply,map_smul,(s.compact g).2 x]
    · simpa only [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] using
        (LinearMap.congr_fun h (s.rep g x)).symm

theorem kernel_le : s.rep.ker ≤ Stabilizer.groupAt s O i := by
  intro g hg
  rw [stabilizer_iff,MonoidHom.mem_ker.mp hg]
  rfl

theorem coset_iff (g h : G) :
    (g : G ⧸ Stabilizer.groupAt s O i) = h ↔
      (s.rep g).conj (O.matrix i) = (s.rep h).conj (O.matrix i) := by
  rw [QuotientGroup.eq,stabilizer_iff,map_mul,map_inv]
  change (s.rep g).conj.symm ((s.rep h).conj (O.matrix i)) = O.matrix i ↔ _
  rw [LinearEquiv.symm_apply_eq,eq_comm]

/-- The orbit under the matrix group, before passing to the cover. -/
def matrixOrbit (C : ClassicalSpace V) (x : Module.End ℂ V) :=
  {y | ∃ k ∈ C.complexK, k.conj x = y}

/-- Use all covering lifts to parametrize the matrix orbit. -/
def cosetMap : (G ⧸ Stabilizer.groupAt s O i) → matrixOrbit C (O.matrix i) :=
  Quotient.lift (fun g ↦ ⟨_,s.rep g,s.compact g,rfl⟩)
    (fun g h e ↦ Subtype.ext ((coset_iff s O i g h).mp (Quotient.sound e)))

theorem cosetMap_bijective : Function.Bijective (cosetMap s O i) := by
  constructor
  · intro a b
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective b
    exact fun e ↦ (coset_iff s O i g h).mpr (congrArg Subtype.val e)
  · rintro ⟨x,k,hk,rfl⟩
    obtain ⟨g,rfl⟩ := s.onto k hk
    exact ⟨g,rfl⟩

def orbitEquiv : (G ⧸ Stabilizer.groupAt s O i) ≃ matrixOrbit C (O.matrix i) :=
  Equiv.ofBijective _ (cosetMap_bijective s O i)

theorem orbitEquiv_mk (g : G) :
    (orbitEquiv s O i g).val = (s.rep g).conj (O.matrix i) := rfl

theorem orbitEquiv_smul (g : G) (y : G ⧸ Stabilizer.groupAt s O i) :
    (orbitEquiv s O i (g • y)).val = (s.rep g).conj (orbitEquiv s O i y).val := by
  obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective y
  change (s.rep (g*h)).conj _ = _
  rw [map_mul]
  rfl

/-- Two lifts of one point differ by a unique element of the full stabilizer. -/
def liftPair : G × Stabilizer.groupAt s O i ≃
    {p : G × G // (s.rep p.1).conj (O.matrix i) = (s.rep p.2).conj (O.matrix i)} where
  toFun p := ⟨(p.1,p.1*p.2.val),(coset_iff s O i _ _).mp (QuotientGroup.eq.mpr
    (by rw [inv_mul_cancel_left]; exact p.2.prop))⟩
  invFun p := (p.val.1,⟨p.val.1⁻¹*p.val.2,QuotientGroup.eq.mp ((coset_iff s O i _ _).mpr p.prop)⟩)
  left_inv p := Prod.ext rfl (Subtype.ext (inv_mul_cancel_left _ _))
  right_inv p := Subtype.ext (Prod.ext rfl (mul_inv_cancel_left _ _))

theorem liftPair_formula (g : G) (u : Stabilizer.groupAt s O i) :
    (liftPair s O i (g,u)).val = (g,g*u.val) := rfl

theorem matrixOrbit_mem {x y : Module.End ℂ V} :
    y ∈ matrixOrbit C x ↔ ∃ k ∈ C.complexK, k.conj y = x := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨k⁻¹,C.complexK.inv_mem hk,k.conj.symm_apply_apply x⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨k⁻¹,C.complexK.inv_mem hk,k.conj.symm_apply_apply y⟩

theorem one_base [FiniteDimensional ℂ V] {x : Module.End ℂ V} (hx : x ∈ C.p)
    (hc : HasColumns x xs) :
    ∃! i : (orbitRanks C xs).points, x ∈ matrixOrbit C ((orbitRanks C xs).matrix i) := by
  simpa only [matrixOrbit_mem] using orbitRanks_unique hx hc

end BMSZ.Homogeneous
