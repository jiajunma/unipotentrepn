import CombUnipotent.Moment.Powers
import CombUnipotent.Orbit.LeviFullClosure
import CombUnipotent.Analysis.IntegralPolarTransitive
import CombUnipotent.Analysis.IntegralTangentCorrection

/-! # The full moment image and joint orbit in JAMS Lemmas 8.7 and 8.9

Both moment maps here have domain the entire Hom space. The reverse inclusion
uses a nondegenerate realization of every smaller target and the ranks of all
positive powers. No stable range or polarized nonemptiness is assumed.
-/

noncomputable section

namespace BMSZ.AC

open Module LinearMap Orbit Orbit.Levi ClassicalSpace
open Analysis.SectionTen.Moment
open BMSZ.Moment (Mode)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {xs : DualPart}
  {x : Module.End ℂ W} {f : W →ₗ[ℂ] V}

/-- Full orthogonal or symplectic locus, keeping both components for very even
diagrams. The ambient endomorphisms have to be skew for the given form. -/
def rankLocus (P : ClassicalSpace W) (xs : DualPart) : Set (Module.End ℂ W) :=
  {x | x ∈ P.g ∧ Below x xs}

/-- The specialization direction of the classical closure criterion for occurring
diagrams. See `BMSZ.AC.closure_order` for its proof on zero spaces and padded lists as well. -/
def ClosureOrder (P : ClassicalSpace W) (xs : DualPart) : Prop :=
  (shape P xs).Nonempty → rankLocus P xs ⊆ shapeClosure P xs

theorem closure_rank [FiniteDimensional ℂ W] (P : ClassicalSpace W) (xs : DualPart) :
    shapeClosure P xs ⊆ rankLocus P xs := by
  let := Zariski.topology (Module.End ℂ W)
  intro x hx
  have test (p : Module.End ℂ W → ℂ) (hp : p ∈ Zariski.functions (Module.End ℂ W))
      (he : p x ≠ 0) : ∃ y ∈ shape P xs, p y ≠ 0 := by
    obtain ⟨y,hy,h⟩ := mem_closure_iff.mp hx {y | p y ≠ 0}
      (fun _ h ↦ ⟨p,hp,h,fun _ h ↦ h⟩) he
    exact ⟨y,h,hy⟩
  constructor
  · apply (Submodule.Quotient.mk_eq_zero _).mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro l
    by_contra hn
    obtain ⟨y,hy,he⟩ := test _ (Zariski.linear (l.comp P.g.mkQ)) hn
    exact he (by
      rw [LinearMap.comp_apply,show P.g.mkQ y = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr hy.1,map_zero])
  intro n
  obtain ⟨p,hp,hx',hr⟩ := Zariski.lower x n
  obtain ⟨y,hy,he⟩ := test p hp (hx' ▸ one_ne_zero)
  exact (hr y he).trans_eq (hy.2 n)

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]

/-- The Jordan stratum used in the closure statements is exactly one full orbit. -/
theorem shape_orbit (hx : x ∈ shape P xs) : shape P xs = Mode.full.orbit P x := by
  ext y
  constructor
  · intro hy
    obtain ⟨a,ha,he⟩ := (nilpotent_isometry rfl hx.1 hy.1 hx.2).mpr hy.2
    refine ⟨a,ha,?_⟩
    ext v
    obtain ⟨u,rfl⟩ := a.surjective v
    rw [LinearEquiv.conj_apply_apply,a.symm_apply_apply,he]
  rintro ⟨a,ha,rfl⟩
  exact shape_conjugate hx ha

omit [FiniteDimensional ℂ V] in
theorem left_skew (hd : P.IsHoweDual Q) (f : W →ₗ[ℂ] V) : P.momentLeft Q f ∈ P.g := by
  intro u v
  unfold momentLeft
  rw [LinearMap.comp_apply,LinearMap.comp_apply,P.bilAdjoint_spec_left Q hd,
    P.bilAdjoint_spec,neg_add_cancel]

theorem descent_le {n : ℕ} (h : DualPart.RegularDescent xs n) : xs.tail.sum ≤ n :=
  h.elim (fun e ↦ e.ge) (fun h ↦ h.1.le)

theorem descent_size {n : ℕ} (h : DualPart.RegularDescent xs n) :
    (DualPart.momentDescent xs n).sum = n := by
  rw [DualPart.momentDescent,DualPart.sum_addFirst,Nat.add_sub_of_le (descent_le h)]

omit [FiniteDimensional ℂ V] in
theorem regular_partner (h : DualPart.RegularDescent xs (finrank ℂ V))
    (hx : HasColumns (P.momentLeft Q f) xs) (hn : (Q.B.restrict (range f)).Nondegenerate) :
    HasColumns (P.momentRight Q f) (DualPart.momentDescent xs (finrank ℂ V)) := by
  rintro (_|n)
  · rw [Orbit.rank_zero,List.drop_zero,descent_size h]
  rw [BMSZ.Moment.Mode.power_rank P Q f hn,hx,tail_drop]

theorem attain (hd : P.IsHoweDual Q) (h : DualPart.RegularDescent xs (finrank ℂ V))
    (hx : x ∈ rankLocus P xs) : ∃ f, Mode.full.Fibre P Q x f := by
  have hr := hx.2 1
  rw [List.drop_one,powerRank,pow_one] at hr
  exact (Mode.full.attained_iff P Q hd x).mp
    ((Mode.full_attained_iff P Q hd hx.1).mpr (hr.trans (descent_le h)))

/-- Lemma 8.7 in rank coordinates. -/
theorem rank_image (hd : P.IsHoweDual Q) (h : DualPart.RegularDescent xs (finrank ℂ V))
    (ht : xs.sum = finrank ℂ W) :
    P.momentLeft Q '' (P.momentRight Q ⁻¹'
      rankLocus Q (DualPart.momentDescent xs (finrank ℂ V))) = rankLocus P xs := by
  ext x
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨left_skew hd f,Below.transfer (P.bilAdjoint Q f) f h ht hf.2⟩
  intro hx
  obtain ⟨f,_,he,hn⟩ := attain hd h hx
  refine ⟨f,⟨MomentTangent.right_skew hd f,?_⟩,he⟩
  rintro (_|n)
  · rw [Orbit.rank_zero,List.drop_zero,descent_size h]
  rw [BMSZ.Moment.Mode.power_rank P Q f hn,he,tail_drop]
  exact hx.2 _

/-- The joint orbit is defined by equality of the two Jordan types. -/
def joint (P : ClassicalSpace W) (Q : ClassicalSpace V) (xs : DualPart) :=
  {f | P.momentLeft Q f ∈ shape P xs ∧
    P.momentRight Q f ∈ shape Q (DualPart.momentDescent xs (finrank ℂ V))}

theorem joint_iff (hd : P.IsHoweDual Q) (h : DualPart.RegularDescent xs (finrank ℂ V)) :
    f ∈ joint P Q xs ↔ P.momentLeft Q f ∈ shape P xs ∧
      (Q.B.restrict (range f)).Nondegenerate := by
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨hx,(P.range_nondegenerate_iff Q f).mpr
      (PolarOrbit.full_image hd h hx.2 (fun n ↦ (hy.2 n).le))⟩
  rintro ⟨hx,hn⟩
  exact ⟨hx,MomentTangent.right_skew hd f,regular_partner h hx.2 hn⟩

/-- Nonemptiness, containment in the regular locus and transitivity on the
entire joint space, including the positive excess case. -/
theorem joint_orbit (hd : P.IsHoweDual Q) (h : DualPart.RegularDescent xs (finrank ℂ V))
    (ht : (shape P xs).Nonempty) :
    ∃ f ∈ joint P Q xs, ∀ g, g ∈ joint P Q xs ↔
      ∃ r ∈ P.isometryGroup, ∃ s ∈ Q.isometryGroup, howeAction (r,s) f = g := by
  obtain ⟨x,hx⟩ := ht
  obtain ⟨f,hf⟩ := attain hd h (x := x) ⟨hx.1,fun n ↦ (hx.2 n).le⟩
  refine ⟨f,(joint_iff hd h).mpr ⟨hf.2.1.symm ▸ hx,hf.2.2⟩,fun g ↦ ?_⟩
  refine Iff.trans ?_ (Mode.full.one_orbit P Q hd hf (g := g))
  rw [joint_iff hd h,shape_orbit hx,Mode.full.over_iff]
  exact (and_iff_right (show g ∈ Mode.full.domain P Q from Submodule.mem_top)).symm

end BMSZ.AC
