import CombUnipotent.Analysis.IntegralBundleReturn
import CombUnipotent.Analysis.IntegralMarkOrbitIncidence
import CombUnipotent.Orbit.BundleMatching

/-!
# The complementary rank is the defect of the prescribed descent

The two ranks in Proposition 10.5 are ranks of actual quotient fibres.
Read the dimension of the removed subspace from the first power of the
target, and use the signed incidence theorem for the two specified matrices.
Only the underlying signed rows of the labels enter this calculation.
-/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Bundle
open Module LinearMap BMSZ.Orbit
open BMSZ.Analysis BMSZ.Analysis.SectionTen.Moment
open OrbitFibre OrbitFibre.Polarized Characters

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C}
  {M : Type*} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}
  {k : Kind} {xs : DualPart} {x : Module.End ℂ V} {y : Module.End ℂ W}

structure Incident (C : ClassicalSpace V) (D : ClassicalSpace W) (xs : DualPart)
    (f : V →ₗ[ℂ] W) : Prop where
  dual : C.IsHoweDual D
  polar : f ∈ C.polarization D
  large : HasColumns (C.momentLeft D f) xs
  small : HasColumns (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W))
  regular : DualPart.RegularDescent xs (finrank ℂ W)

theorem incident_iff {E F : ILS} (hr : Graded.Realizes C k) (hd : C.IsHoweDual D)
    (hx : x ∈ C.p) (hy : y ∈ D.p) (hc : HasColumns x xs)
    (hc' : HasColumns y (DualPart.momentDescent xs (finrank ℂ W)))
    (h : DualPart.RegularDescent xs (finrank ℂ W)) (hF : Fits C x F) (hE : Fits D y E)
    (ht : SYD.Typed k F.unmark) (hu : SYD.Typed k.dual E.unmark) :
    (∃ f, Incident C D xs f ∧ C.momentLeft D f = x ∧ C.momentRight D f = y) ↔
      SYD.Descends F.unmark E.unmark := by
  rw [← Graded.regular_incidence hr hd hx hy hc hc' h hF hE ht hu]
  constructor
  · rintro ⟨f,hf,rfl,rfl⟩
    exact ⟨f,hf.polar,rfl,rfl⟩
  · rintro ⟨f,hf,rfl,rfl⟩
    exact ⟨f,⟨hd,hf,hc,hc',h⟩,rfl,rfl⟩

namespace Incident

theorem kernel (h : Incident C D xs f) : ker f = ker (C.momentLeft D f) :=
  full_image h.dual h.regular h.large (fun i ↦ (h.small i).le)

theorem defect (h : Incident C D xs f) :
    finrank ℂ (ker (C.bilAdjoint D f)) = finrank ℂ W - xs.tail.sum := by
  have ht := h.large 1
  rw [powerRank,pow_one,List.drop_one] at ht
  have hw := (C.bilAdjoint D f).finrank_range_add_finrank_ker
  rw [MomentTangent.adjoint_rank h.dual] at hw
  have hv := f.finrank_range_add_finrank_ker
  rw [h.kernel] at hv
  have hl := (C.momentLeft D f).finrank_range_add_finrank_ker
  omega

theorem naive_rank (h : Incident C D xs f) (hn : finrank ℂ W = xs.tail.sum)
    (hc : Descended d t f) :
    finrank ℂ (Output d t f) = finrank ℂ (Fibre M (C.momentRight D f)) :=
  (naiveEquiv h.kernel (by rw [h.defect, hn, Nat.sub_self]) hc).finrank_eq

theorem boundary_rank [Module.Finite (Poly W) M] (h : Incident C D xs f)
    (hg : Good k xs (finrank ℂ W)) (hn : finrank ℂ W ≠ xs.tail.sum)
    (hc : Descended d t f) :
    finrank ℂ (Output d t f) + finrank ℂ (Output (Cycle.multiplied d (character s 1 1)) t f) =
      finrank ℂ (Fibre M (C.momentRight D f)) := by
  let := finite_fibre M (C.momentRight D f)
  refine rank_pair h.kernel h.dual h.polar ?_ hc
  rw [h.defect]
  have := hg.extra
  have := hg.le
  omega

end Incident

omit [FiniteDimensional ℂ W] in
theorem descended_of_linear (d : Polarized.Compatible s u) (t : Cover H C)
    (f : V →ₗ[ℂ] W) (hs : Function.Injective s.rep) : Descended d t f := by
  intro l hl
  have he : l = 1 := Subtype.ext (hs (hl.trans (map_one _).symm))
  rw [he, map_one]

omit [FiniteDimensional ℂ W] in
theorem descended_of_scalar (d : Polarized.Compatible s u) (t : Cover H C)
    (f : V →ₗ[ℂ] W)
    (hs : ∀ i, s.rep i = 1 → ∀ m : M, s.vacuum i • u i m = m) : Descended d t f := by
  intro l hl
  apply LinearMap.ext
  intro z
  obtain ⟨m,rfl⟩ := (multiple M (point (C.momentRight D f)).asIdeal).mkQ_surjective z
  rw [d.joint_mk, ← LinearMap.map_smul_of_tower, hs l.val hl]
  rfl

omit [FiniteDimensional ℂ W] in
theorem descended_twist {χ : G →* ℂ} (hc : Descended d t f)
    (hχ : ∀ i, s.rep i = 1 → χ i = 1) : Descended (Cycle.multiplied d χ) t f := by
  intro l hl
  rw [joint_twist]
  change χ l.val • d.joint t f l = 1
  rw [hχ _ hl, one_smul, hc _ hl]

end BMSZ.ClassicalSpace.PolarOrbit.Bundle
