import CombUnipotent.Analysis.IntegralCycleReflectionCharacters
import CombUnipotent.Analysis.IntegralTenFirst

/-! # The one-dimensional starting representations of Section 10.3 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS
open BMSZ.Orbit.MYD
open scoped Classical Fibres

universe u
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C}
  {η : G →* ℂ} {b : Kind} {xs : DualPart} {O : OrbitRanks V xs}
  {K : Type*} {ρ : K → G} {M : Type u} [AddCommGroup M] [Module (Poly V) M]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M}
  {d : Polarized.Compatible s v}

open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
variable [FiniteDimensional ℂ V] (h : finrank ℂ V ≤ 1)

include h

theorem tiny_scalar (p : Module.End ℂ V) : ∃ c : ℂ, p = c • LinearMap.id := by
  rcases Nat.eq_zero_or_pos (finrank ℂ V) with h₀|h₁
  · have := Module.finrank_zero_iff.mp h₀
    exact ⟨0,LinearMap.ext (fun _ ↦ Subsingleton.elim _ _)⟩
  exact (LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one (le_antisymm h h₁) p).exists

theorem tiny_central (C : ClassicalSpace V) (x : Module.End ℂ V) :
    central C x = C.k := by
  obtain ⟨c,rfl⟩ := tiny_scalar h x
  refine le_antisymm inf_le_left (fun p hp ↦ mem_central.mpr ⟨hp,?_⟩)
  apply LinearMap.ext
  intro y
  change p (c • y) = c • p y
  exact map_smul p c y

theorem tiny_square (s : PolarOrbit.Cover G C) (g : G) : s.rep (g*g) = s.rep 1 := by
  obtain ⟨c,he⟩ := tiny_scalar h (s.rep g).toLinearMap
  have hg (x) : s.rep g x = c • x := LinearMap.congr_fun he x
  rw [map_mul,map_one]
  apply LinearEquiv.ext
  intro x
  change s.rep g (s.rep g x) = x
  apply sub_eq_zero.mp
  apply C.nondegenerate.1
  intro y
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,← (s.compact g).1 x y]
  rw [hg (s.rep g x),hg y,map_smul,map_smul,LinearMap.smul_apply]

theorem tiny_normal {H W : Type} [Group H] [AddCommGroup W] [Module ℂ W]
    {D : ClassicalSpace W} {t : PolarOrbit.Cover H D} {ν : H →* ℂ}
    {γ : RootType} {z : Signs} (a : Vacuum s t γ C.gradingSignature z η ν)
    (hs : RootDensity.Valid (ordinary γ).dual C.gradingSignature.1 C.gradingSignature.2)
    (g : G) : η g * η g = 1 := by
  have hv := a.left g
  have hm : C.gradingSignature.1 = C.gradingSignature.2 → gradeDet C (s.rep g) 1 = 1 := by
    intro he
    have hh := C.gradingSignature_sum
    have hz : finrank ℂ V = 0 := by omega
    have := Module.finrank_zero_iff.mp hz
    exact grade_kernel (LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _)
  cases γ <;> simp only [ordinary,Kind.dual,RootDensity.Valid,reduceCtorEq,or_self,
    or_true,true_or,ite_true,ite_false] at hv hs
  all_goals first | rw [← pow_two,hv.2,hm hs] | rw [hv.2,mul_one]

theorem tiny_admissible (hn : Normal s η) (he : ∀ g, η g * η g = 1)
    (ha : d.Algebraic) (x : Module.End ℂ V) : FibreAdmissible d x := by
  have hi (g : G) (m : M) : v g (v g m) = m := by
    have hu := hn.descend ha (tiny_square h s g) m
    rwa [mul_inv_rev,map_mul,he,one_smul,inv_one,map_one,one_smul,d.mul,d.one] at hu
  have hh (g : G) (hg : (s.rep g⁻¹).conj x = x) :
      (d.fibre hg) ^ 2 = 1 := by
    rw [pow_two]
    apply LinearMap.ext
    intro y
    let Q := (multiple M (Moment.point x).asIdeal).mkQ
    obtain ⟨m,rfl⟩ := (multiple M (Moment.point x).asIdeal).mkQ_surjective y
    exact congrArg Q (hi g m)
  intro p hp k hk m φ
  have ht : tr (ad p) (central C x) = 0 := by
    rw [tiny_central h]
    exact trace_compact hp.1
  simp only [hh,one_apply_eq_self,ht,zero_mul]
  exact hasDerivAt_const _ _

theorem tiny_pair (J : Indexed s O) (hn : Normal s η) (hr : Realizes C b)
    (hc : Correction s η) (hρ : Covers s ρ) (he : ∀ g, η g * η g = 1)
    {u : K → M →+ M} (hu : Valid s ρ xs u) :
    ((associated J hρ).value u,((J.reduced hn).associated hρ).value u) ∈ paired s O b η := by
  obtain ⟨hN,⟨r,hm⟩,v,rfl,d,ha⟩ := valid_iff.mp hu
  apply pair_associated J hn hr hc hρ ha hm
  intro n _ i
  exact tiny_admissible h hn he (ha.layer _ _) _

omit h in
theorem tiny_read {S : InductionStep.Stage} {s : PolarOrbit.Cover G S.space}
    {O : OrbitRanks S.V xs} (J : Indexed s O) (hn : Normal s η) (hr : Realizes S.space b)
    (hc : Correction s η) {ρ : S.native.K → G} (hρ : Covers s ρ)
    (he : ∀ g, η g * η g = 1) (hs : S.sig.dim ≤ 1)
    {I : Type*} [Fintype I] {P : Paths S.V S.G I}
    (R : Characters.Realization (S := S) P ((J.reduced hn).associated hρ))
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [ContinuousSMul ℂ Y]
    {t : S.G →* (Y →L[ℂ] Y)} {w : MarkedCycle} (hw : S.cycles.has t w) :
    ∃ (F : Layers S.V Y) (f : Layers.Good P S.native.K.subtype (⇑t) F),
      Valid s ρ xs f.compact ∧ ((associated J hρ).value f.compact,w) ∈ paired s O b η := by
  obtain ⟨_,F,f,hf,rfl⟩ := (R.read t w).mp hw
  have hd := S.dimension_eq.trans_le hs
  exact ⟨F,f,hf,tiny_pair hd J hn hr hc hρ he hf⟩

omit h

open InductionStep _root_.Quaternionic

theorem stage_kind (S : Stage) : Realizes S.space S.sig.kind := by
  rw [Realizes,S.native.matched.d,S.native.matched.eps,Polar.Lie.sign,Polar.Lie.grading,
    Polar.Lie.diagonal]
  cases S.sig.kind <;> exact ⟨rfl,rfl⟩

theorem stage_valid (S : Stage) :
    RootDensity.Valid S.sig.kind S.space.gradingSignature.1 S.space.gradingSignature.2 := by
  rw [S.native.matched.signature]
  exact S.sig.valid

theorem paint_free {S : Stage} {p : Paint xs} (a : p.Realizes S) : MultiplicityFree S.cycle := by
  rw [a.cycle]
  cases p with
  | plain τ w _ _ => exact MultiplicityFree.realize (τ.cycle_multiplicity w)
  | symp h t =>
    rw [Paint.cycle,markedC_eq,putMarks_basis]
    exact MultiplicityFree.generator _
  | orth h t =>
    rw [Paint.cycle,markedD_eq,putMarks_basis]
    exact MultiplicityFree.generator _

variable {S : Stage} {s' : PolarOrbit.Cover G S.space}
  {O' : OrbitRanks S.V xs} (J : Indexed s' O') {r : S.native.K → G} (hρ : Covers s' r)
  {I : Type*} [Fintype I] (P : Paths S.V S.G I) {X : Smooth S}

/-- Witness carried from a smaller stage. It records the compact action
of an actual filtration and its pairing with the prescribed marking. -/
def RealizedPair (η : G →* ℂ) (X : Smooth S) : Prop :=
  ∃ (F : Layers S.V X.E) (f : Layers.Good P S.native.K.subtype (⇑X.π) F),
    Valid s' r xs f.compact ∧
      ((associated J hρ).value f.compact,S.cycle) ∈ paired s' O' S.sig.kind η

theorem initial_pair (hn : Normal s' η) (hc : Correction s' η) (he : ∀ g, η g * η g = 1)
    (R : Characters.Realization (S := S) P ((J.reduced hn).associated hρ)) (u : Initial X) :
    RealizedPair J hρ P η X :=
  tiny_read J hn (stage_kind S) hc hρ he u.size R u.origin

theorem ordinary_initial {H W : Type} [Group H] [AddCommGroup W] [Module ℂ W]
    {D : ClassicalSpace W} {t : PolarOrbit.Cover H D} {ν : H →* ℂ}
    {γ : RootType} {z : Signs} (a : Vacuum s' t γ S.space.gradingSignature z η ν)
    (hk : S.sig.kind = (ordinary γ).dual)
    (R : Characters.Realization (S := S) P ((J.reduced (normal_source a)).associated hρ))
    (u : Initial X) : RealizedPair J hρ P η X := by
  have hs := stage_valid S
  rw [hk] at hs
  exact initial_pair J hρ P (normal_source a) (correction a)
    (tiny_normal (S.dimension_eq.trans_le u.size) a hs) R u

theorem star_initial {H W : Type} [Group H] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {D : ClassicalSpace W} {t : PolarOrbit.Cover H D} (a : StarVacuum s' t)
    (R : Characters.Realization (S := S) P ((J.reduced (star_normals a).1).associated hρ))
    (u : Initial X) : RealizedPair J hρ P 1 X :=
  initial_pair J hρ P (star_normals a).1 (star_correction a) (fun _ ↦ one_mul _) R u

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
