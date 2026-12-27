import CombUnipotent.Analysis.IntegralCycleIncident

/-! # Assembling the geometric summands from the unique source fibre -/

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
open Graded
variable {b : Kind} (A : Indexed s (source D xs)) (J : Indexed (dualCover t) (orbitRanks C xs))
  {φ : MarkedCycle →ₗ[ℤ] MarkedCycle}

/-- The two independent local checks used in the summation argument. -/
structure Local (ν : H →* ℂ) (η : G →* ℂ) (d : Polarized.Compatible s u) (b : Kind)
    (φ : MarkedCycle →ₗ[ℤ] MarkedCycle) : Prop where
  off : ∀ (i : (source D xs).points) (j : (orbitRanks C xs).points) (F : ILS), Fits C ((orbitRanks C xs).matrix j) F → MYD.Typed b F →
    ¬ incident C D β ((orbitRanks C xs).matrix j) i →
    φ (A.term η d i) F.marked = 0
  over : ∀ (i : (source D xs).points) (j : (orbitRanks C xs).points) (F : ILS), Fits C ((orbitRanks C xs).matrix j) F → MYD.Typed b F →
    ∀ z ∈ points C D xs β ((orbitRanks C xs).matrix j),
      C.momentRight D (β z) = (source D xs).matrix i →
      J.summand U c ν d j F.marked = φ (A.term η d i) F.marked

theorem Local.at_orbit (h : Local U c A J ν η d b φ) (hr : Realizes C b)
    (j : (orbitRanks C xs).points) (hf : Fits C ((orbitRanks C xs).matrix j) F)
    (ht : MYD.Typed b F) :
    (J.table ν).lift U c d F.marked = ∑ i, φ (A.term η d i) F.marked := by
  have he := ((point_iff hf (J.fits j)).mpr (fun _ _ _ ↦ rfl)).trans (J.signed j)
  rw [J.lift_one U c ν d j he]
  let x := (orbitRanks C xs).matrix j
  have hx := J.slice j
  have hc := (orbitRanks C xs).column j j.prop
  by_cases hp : (points C D xs β x).Nonempty
  · obtain ⟨i,hi⟩ := incident_exists c hr hx hc hf hp
    rw [Finset.sum_eq_single i]
    · obtain ⟨z,hz,h₁⟩ := hi
      exact h.over i j F hf ht z hz h₁
    · intro k _ hn
      exact h.off k j F hf ht (fun hk ↦ hn (incident_unique c A hr hx hc hf hk hi))
    simp
  rw [Finset.sum_eq_zero (fun i _ ↦ h.off i j F hf ht
    (by rintro ⟨z,hz,_⟩; exact hp ⟨z,hz⟩))]
  rw [Indexed.summand,geometric,dite_eq_right hp]
  rfl

theorem Local.assemble (h : Local U c A J ν η d b φ) (hr : Realizes C b)
    (hn : Normal s η)
    (hp : ∀ i, φ (A.term η d i) ∈ fibreSpan b xs C.gradingSignature) :
    (J.table ν).lift U c d = φ ((A.reduced hn).value d) := by
  change _ = φ (∑ i, A.term η d i)
  rw [map_sum]
  apply fibre_ext (J.lift_fibre U c hr) (Submodule.sum_mem _ (fun i _ ↦ hp i))
  intro F ht hs hz
  obtain ⟨x,hx,hc,hF⟩ := (matrix_iff hr).mpr ⟨ht.signed,hz,hs⟩
  let j : (orbitRanks C xs).points := ⟨_,orbitRanks_fits hx hc hF⟩
  have hf : Fits C ((orbitRanks C xs).matrix j) F := by
    have hu : SYD.point F.unmark = SYD.point (J.base j).unmark := (J.signed j).symm
    exact fun n a ha ↦ (hF n a ha).trans ((point_iff hF (J.fits j)).mp hu n a ha)
  rw [sum_apply]
  exact h.at_orbit U c A J hr j hf ht

end BMSZ.Analysis.SectionTen.Moment.Cycle
