import CombUnipotent.Analysis.IntegralPolarCover
import CombUnipotent.Analysis.IntegralInfinitesimalRepresentatives

/-! # The actual source stabilizer action on the graded fibre -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit MvPolynomial
open scoped Classical TensorProduct

variable {V W G H M : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P} {f : W →ₗ[ℂ] V}
  [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {u : G → M →+ M} {g : G} {k : H}

/-- A compatible action on a module over the polynomial algebra. -/
structure Compatible (s : Cover G Q) (u : G → M →+ M) : Prop where
  one : ∀ m, u 1 m = m
  mul : ∀ g h m, u (g*h) m = u g (u h m)
  linear : ∀ g (c : ℂ) m, u g (c • m) = c • u g m
  semi : ∀ g (p : Poly V) m, u g (p • m) =
    rename (conjugate (s.rep g⁻¹)) p • u g m

namespace Compatible

variable (d : Compatible s u) {y : Module.End ℂ V}

omit [IsScalarTower ℂ (Poly V) M] in
include d in
theorem stable (hg : (s.rep g⁻¹).conj y = y) (m : M)
    (hm : m ∈ multiple M (point y).asIdeal) : u g m ∈ multiple M (point y).asIdeal := by
  refine Submodule.smul_induction_on hm ?_ ?_
  · intro p hp m _
    rw [d.semi]
    apply Submodule.smul_mem_smul _ Submodule.mem_top
    apply RingHom.mem_ker.mpr
    rw [conjugate_eval,hg]
    exact RingHom.mem_ker.mp hp
  intro a b ha hb
  rw [map_add]
  exact Submodule.add_mem _ ha hb

def fibre (d : Compatible s u) (hg : (s.rep g⁻¹).conj y = y) : Module.End ℂ (Fibre M y) :=
  let T := (multiple M (point y).asIdeal).restrictScalars ℂ
  let U : Module.End ℂ M :=
    { toFun := u g
      map_add' := map_add _
      map_smul' := d.linear g }
  T.mapQ T U (fun m hm ↦ d.stable hg m hm)

theorem fibre_mk (hg : (s.rep g⁻¹).conj y = y) (m : M) :
    d.fibre hg ((multiple M (point y).asIdeal).mkQ m) =
      (multiple M (point y).asIdeal).mkQ (u g m) := rfl

variable [FiniteDimensional ℂ W]

def joint (d : Compatible s u) (t : Cover H P) (f : W →ₗ[ℂ] V) :
    s.stabilizer f →* Module.End ℂ (Fibre M (P.momentRight Q f)) where
  toFun := fun l ↦ s.vacuum l.val • d.fibre (s.stabilizer_matches t l).inverse.centralizes
  map_one' := by
    apply LinearMap.ext
    intro v
    obtain ⟨m,rfl⟩ := (multiple M (point (P.momentRight Q f)).asIdeal).mkQ_surjective v
    rw [LinearMap.smul_apply,fibre_mk,Subgroup.coe_one,map_one,one_smul,d.one]
    rfl
  map_mul' := by
    intro l r
    apply LinearMap.ext
    intro v
    obtain ⟨m,rfl⟩ := (multiple M (point (P.momentRight Q f)).asIdeal).mkQ_surjective v
    rw [mul_apply_eq_comp,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      fibre_mk,fibre_mk,map_smul,fibre_mk,Subgroup.coe_mul,map_mul,d.mul,mul_smul]

theorem joint_mk (t : Cover H P) (l : s.stabilizer f) (m : M) :
    d.joint t f l ((multiple M (point (P.momentRight Q f)).asIdeal).mkQ m) =
      s.vacuum l.val • (multiple M (point (P.momentRight Q f)).asIdeal).mkQ (u l.val m) := rfl

end Compatible

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
