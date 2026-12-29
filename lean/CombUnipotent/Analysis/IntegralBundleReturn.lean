import CombUnipotent.Analysis.IntegralBundlePolar

/-!
# The stabilizer of the return step through B or D

Let f : V → W be the first match and g : Z → V the second one. A
stabilizer element at g acts trivially modulo the kernel of the first
map. Its partner in the original source can therefore be the identity.
This proves full rank on both allowed cuts without assumptions about
the irreducible constituents of the original source fibre.
-/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Bundle
open Module LinearMap BMSZ.Orbit
open BMSZ.Analysis.SectionTen.Moment
open OrbitFibre OrbitFibre.Polarized

variable {V W Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [FiniteDimensional ℂ Z] {C : ClassicalSpace V} {D : ClassicalSpace W} {P : ClassicalSpace Z}
  {f : V →ₗ[ℂ] W} {g : Z →ₗ[ℂ] V}
  {H G K : Type*} [Group H] [Group G] [Group K]
  {s : Cover G D} {t : Cover H C} {b : Cover K P}
  {M : Type*} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}

omit [FiniteDimensional ℂ W] in
theorem unit_partner (b : Cover K P) (s : Cover G D)
    (hk : ker f = ker (C.momentLeft D f))
    (hm : ker (C.momentLeft D f) = ker (P.momentRight C g)) (l : t.stabilizer g) :
    s.Matches t f 1 l.val := by
  intro x
  have h : t.rep l.val x - x ∈ ker f := by
    rw [hk, hm, mem_ker, momentRight, LinearMap.comp_apply, map_sub,
      (t.stabilizer_matches b l).adjoint, map_one, one_apply_eq_self, sub_self, map_zero]
  rw [mem_ker, map_sub, sub_eq_zero] at h
  rw [map_one, one_apply_eq_self, h]

omit [FiniteDimensional ℂ W] in
theorem partner_identity (d : Polarized.Compatible s u)
    {k : H} (m : s.Matches t f 1 k) (hv : t.vacuum k = 1) :
    actionAt d m = 1 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (moving (d.joint t f)).mkQ_surjective y
  obtain ⟨z,rfl⟩ := (multiple M (point (C.momentRight D f)).asIdeal).mkQ_surjective x
  rw [action_mk, hv, map_one, mul_one, one_smul, d.fibre_mk, d.one]
  rfl

/-- The action of the second stabilizer includes the vacuum on its
source. For an orthogonal intermediate group that character is trivial. -/
def returning (b : Cover K P) (d : Polarized.Compatible s u)
    (hk : ker f = ker (C.momentLeft D f))
    (hm : ker (C.momentLeft D f) = ker (P.momentRight C g))
    (hv : ∀ k, t.vacuum k = 1) :
    t.stabilizer g →* Module.End ℂ (Output d t f) where
  toFun l := t.vacuum l.val • actionAt d (unit_partner b s hk hm l)
  map_one' := by rw [partner_identity d _ (hv _), hv, one_smul]
  map_mul' i j := by
    rw [partner_identity d _ (hv _), partner_identity d _ (hv _), partner_identity d _ (hv _),
      hv, hv, hv, one_smul, mul_one]

omit [FiniteDimensional ℂ W] in
theorem returning_eq (b : Cover K P) (d : Polarized.Compatible s u)
    (hk : ker f = ker (C.momentLeft D f))
    (hm : ker (C.momentLeft D f) = ker (P.momentRight C g))
    (hv : ∀ k, t.vacuum k = 1) (l : t.stabilizer g) :
    returning b d hk hm hv l = 1 := by
  change t.vacuum l.val • actionAt d (unit_partner b s hk hm l) = 1
  rw [partner_identity d _ (hv _), hv, one_smul]

def returnEquiv (b : Cover K P) (hk : ker f = ker (C.momentLeft D f))
    (hm : ker (C.momentLeft D f) = ker (P.momentRight C g))
    (hv : ∀ k, t.vacuum k = 1)
    (hz : finrank ℂ (ker (C.bilAdjoint D f)) = 0) (hc : Descended d t f) :
    (Output d t f ⧸ moving (returning b d hk hm hv)) ≃ₗ[ℂ] Fibre M (C.momentRight D f) :=
  (OrbitFibre.Bundle.trivialEquiv (returning_eq b d hk hm hv)).trans (naiveEquiv hk hz hc)

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] in
theorem orthogonal_vacuum {γ : RootType} {w z : Signs}
    {η : G →* ℂ} {ν : H →* ℂ} (v : Vacuum s t γ w z η ν)
    (ho : ¬ (γ = .C ∨ γ = .M)) (k : H) : t.vacuum k = 1 := by
  have h := v.right k
  rw [ite_eq_right ho] at h
  exact h.1

/-- On each incident second orbit the computation is independent of
the first source action. In particular nothing needs to be semisimple. -/
theorem return_rank (b : Cover K P) (hk : ker f = ker (C.momentLeft D f))
    (hm : ker (C.momentLeft D f) = ker (P.momentRight C g))
    (hv : ∀ k, t.vacuum k = 1)
    (hz : finrank ℂ (ker (C.bilAdjoint D f)) = 0) (hc : Descended d t f) :
    finrank ℂ (Output d t f ⧸ moving (returning b d hk hm hv)) =
      finrank ℂ (Fibre M (C.momentRight D f)) :=
  (returnEquiv b hk hm hv hz hc).finrank_eq

end BMSZ.ClassicalSpace.PolarOrbit.Bundle
