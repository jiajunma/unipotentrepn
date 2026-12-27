import CombUnipotent.Analysis.IntegralCycleGeometric

/-! # A marked coefficient of the total lift is supported on its own signed orbit -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical
universe u
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
variable (r : Reading s (C.momentRight D f) E η χ)
  (v : Vacuum s t γ w z η ν)
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hk : ker f = ker (C.momentLeft D f)) (hn : IsNilpotent (C.momentLeft D f))
  (hg : C.d = ordinaryGrade (ordinary γ))
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type u} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}

variable {ι : Type u} [Fintype ι]
  [Algebra (Poly W) (MvPolynomial ι ℂ)] [Algebra (Poly V) (MvPolynomial ι ℂ)]
  {aa : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {bb : TargetMove (Poly W) (Poly V) H aa}
  {α : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)} {β : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
  {xs : DualPart} {ξ : ι → ℂ} {x : Module.End ℂ V}

open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
variable (U : PolynomialActions s t β aa bb) (c : Polarized C D xs α β)

omit [FiniteDimensional ℂ V] in
theorem weight_off (T : RowTests (dualCover t) x)
    {Y : Type u} [AddCommGroup Y] [Module ℂ Y] (b : T.rows → Y → Y)
    (hn : SYD.point F.unmark ≠ SYD.point R.unmark) :
    (weight T ν R).value b F.marked = 0 := by
  change signs T R (fun i y ↦ scalar T ν i • b i y) F.marked = 0
  rw [signs,sum_apply]
  apply Finset.sum_eq_zero
  intro ε _
  have he : (diagram T R ε).marked ≠ F.marked := by
    intro h
    apply hn
    rw [← forgetPoint_eq,← h,forgetPoint_eq,diagram_unmark]
  simp [generator,Finsupp.smul_single,he]

namespace Indexed
variable {O : OrbitRanks V xs} (J : Indexed (dualCover t) O)

omit [FiniteDimensional ℂ V] in
theorem stays (i : O.points) (k : (J.tests i).rows) :
    (t.rep ((J.tests i).lift k)).conj (O.matrix i) = O.matrix i := by
  apply LinearMap.ext
  intro y
  let g := t.rep ((J.tests i).lift k)
  change g (O.matrix i (g.symm y)) = _
  have h : O.matrix i (g (g.symm y)) = g (O.matrix i (g.symm y)) :=
    ((J.tests i).probe k).commute _
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

def summand (ν : H →* ℂ) (d : Polarized.Compatible s u) (i : O.points) : MarkedCycle :=
  geometric U c d (O.column i i.prop) (J.stays i) (weight (J.tests i) ν (J.base i))

theorem lift_eq (ν : H →* ℂ) (d : Polarized.Compatible s u) :
    (J.table ν).lift U c d = ∑ i, J.summand U c ν d i :=
  Fintype.sum_equiv (enum O) _ _ (fun _ ↦ rfl)

theorem summand_off (ν : H →* ℂ) (d : Polarized.Compatible s u) (i : O.points)
    (hn : SYD.point F.unmark ≠ i.val) : J.summand U c ν d i F.marked = 0 := by
  unfold summand geometric
  split
  · exact weight_off _ _ (by rwa [J.signed])
  rfl

theorem lift_one (ν : H →* ℂ) (d : Polarized.Compatible s u) (i : O.points)
    (he : SYD.point F.unmark = i.val) :
    (J.table ν).lift U c d F.marked = J.summand U c ν d i F.marked := by
  rw [J.lift_eq U c,sum_apply,Finset.sum_eq_single i]
  · intro k _ hki
    exact J.summand_off U c ν d k (fun h ↦ hki (Subtype.ext (h.symm.trans he)))
  simp

theorem lift_off (ν : H →* ℂ) (d : Polarized.Compatible s u)
    (hn : SYD.point F.unmark ∉ O.points) : (J.table ν).lift U c d F.marked = 0 := by
  rw [J.lift_eq U c,sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ J.summand_off U c ν d i (fun h ↦ hn (h.symm ▸ i.prop))

end Indexed

end BMSZ.Analysis.SectionTen.Moment.Cycle
