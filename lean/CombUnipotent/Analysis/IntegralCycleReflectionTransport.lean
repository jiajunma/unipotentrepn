import CombUnipotent.Analysis.IntegralCycleReflectionGeometric
import CombUnipotent.Analysis.IntegralCycleReflectionMultiplicity

/-! # Passing admissible classes and multiplicity one through successive lifts -/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis _root_.ILS

theorem MultiplicityFree.of_le {v w : MarkedCycle} (hw : MultiplicityFree w)
    (h : v ≤ w) (hp : 0 ≤ v) : MultiplicityFree v := by
  have pos (x) (hx : x ∈ v.support) : 0 < v x :=
    lt_of_le_of_ne (hp x) (Finsupp.mem_support_iff.mp hx).symm
  have sub : v.support ⊆ w.support := fun x hx ↦
    Finsupp.mem_support_iff.mpr (ne_of_gt ((pos x hx).trans_le (h x)))
  refine ⟨fun x hx ↦ ?_,fun _ hx _ hy he ↦ hw.inj (sub hx) (sub hy) he⟩
  have hu := (h x).trans_eq (hw.one x (sub hx))
  have hl := pos x hx
  omega

end BMSZ.Orbit.MYD


namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta
open scoped Classical Fibres

universe u
variable {G V H W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C} {xs : DualPart}
  {η : G →* ℂ} {ν : H →* ℂ} {γ : RootType} {b : Kind}
  {ι : Type u} [Fintype ι]
  [Algebra (Poly W) (MvPolynomial ι ℂ)] [Algebra (Poly V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly W) (Poly V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly W) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)]
  {aa : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {bb : TargetMove (Poly W) (Poly V) H aa}
  {α : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)} {β : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
  (U : PolynomialActions s t β aa bb) (c : Polarized C D xs α β)
  (A : Indexed s (source D xs)) (J : Indexed (dualCover t) (orbitRanks C xs))
  {M : Type u} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {v : G → M →+ M}
  {d : Polarized.Compatible s v}
  {K : Type*} {ρ : K → G} (hρ : Covers s ρ)
  [IsNoetherian (Poly W) M] {r : ℕ}
  (ha : d.Algebraic) (hm : power M (input D xs) r = ⊥)
  {Y : (full s (source D xs)).K} {w : MarkedCycle}

theorem paired_fibre {O : OrbitRanks W xs} (B : Indexed s O)
    {p : (full s O).K × MarkedCycle} (hp : p ∈ paired s O b η) :
    p.2 ∈ fibreSpan b xs D.gradingSignature := by
  induction hp using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨i,e,E,hf,ht,_,rfl⟩ := hz
    have hx := B.slice i
    have h := O.column i i.prop
    exact fibreSpan_mem ⟨E,ht,shape_of_fit hx h hf,(signature_eq hx h.nilpotent hf).symm,rfl⟩
  | zero => exact (fibreSpan b xs D.gradingSignature).zero_mem
  | add x y _ _ hx hy => exact (fibreSpan b xs D.gradingSignature).add_mem hx hy

include ha hm in
theorem below_free (hr : Realizes D b) (hn : Normal s η) (hc : Correction s η)
    (hy : (Y,w) ∈ paired s (source D xs) b η) (h : (associated A hρ).value (v ∘ ρ) ≤ Y)
    (hw : MultiplicityFree w) :
    let z := ((A.reduced hn).associated hρ).value (v ∘ ρ)
    ((associated A hρ).value (v ∘ ρ),z) ∈ paired s (source D xs) b η ∧ z ≤ w ∧
    MultiplicityFree z ∧ ∀ n < r, FibreData xs (d.layer (preserves d xs) n) := by
  obtain ⟨hp,hz,hl⟩ := below_pair A hr hc hn hρ ha hm hy h (fun i ↦ hw.weak_le_one i)
  exact ⟨hp,hz,hw.of_le hz (fun x ↦ (paired_component hp x).1),hl⟩

def PairedPrediction (d : Polarized.Compatible s v) (r : ℕ)
    (b : Kind) (ν : H →* ℂ) (p : MarkedCycle) :=
  Prediction U c J d r ν p ∧
    ((table J).upper U c d r,p) ∈ paired (dualCover t) (orbitRanks C xs) b ν

include ha in
theorem paired_prediction (hr : Realizes C b)
    (hn : Normal s η) (hc : Correction s η)
    (hn' : Normal (dualCover t) ν) (hc' : Correction (dualCover t) ν)
    (hv : VacuumSquares s t D.gradingSignature C.gradingSignature)
    (hl : ∀ n < r, FibreData xs (d.layer (preserves d xs) n))
    {p : MarkedCycle} (he : (J.table ν).upper U c d r = p) :
    PairedPrediction U c J d r b ν p := by
  have h := pair_upper U c J hr hn hc hn' hc' hv ha hl
  rw [he] at h
  exact ⟨⟨he,paired_weak J h⟩,h⟩

include ha hm

theorem ordinary_paired
    (hg : C.d = ordinaryGrade (ordinary γ)) (hε : C.ε = C.d)
    (hp : Partition (BMSZ.Orbit.orthogonal (ordinary γ)) xs)
    (a : Vacuum s t γ D.gradingSignature C.gradingSignature η ν)
    (hs : RootDensity.Valid (ordinary γ).dual D.gradingSignature.1 D.gradingSignature.2)
    (ht : RootDensity.Valid (ordinary γ) C.gradingSignature.1 C.gradingSignature.2)
    (hl : ∀ n < r, FibreData xs (d.layer (preserves d xs) n)) :
    PairedPrediction U c J d r (ordinary γ) ν (MYD.formula (ordinary γ) xs D.gradingSignature
      C.gradingSignature (((A.reduced (normal_source a)).associated hρ).value (v ∘ ρ))) :=
  paired_prediction U c J ha (Realizes.ordinary hg hε) (normal_source a) (correction a)
    (normal_target a) (target_correction a) (ordinary_squares a hs ht) hl
    (ordinary_many_upper U c A J hρ ha hm hg hε hp a hl)

theorem star_paired
    (hr : Realizes C b) (hq : quaternionic b) (hp : Partition (BMSZ.Orbit.orthogonal b) xs)
    (a : StarVacuum s t)
    (hs : RootDensity.Valid b.dual D.gradingSignature.1 D.gradingSignature.2)
    (ht : RootDensity.Valid b C.gradingSignature.1 C.gradingSignature.2)
    (hl : ∀ n < r, FibreData xs (d.layer (preserves d xs) n)) :
    PairedPrediction U c J d r b 1 (MYD.formula b xs D.gradingSignature
      C.gradingSignature (((A.reduced (star_normals a).1).associated hρ).value (v ∘ ρ))) :=
  paired_prediction U c J ha hr (star_normals a).1 (star_correction a)
    (star_normals a).2 (target_star_correction a) (star_squares a (hr.dual c.dual) hq hs ht) hl
    (star_many_upper U c A J hρ ha hm hr hq hp a hl)

theorem ordinary_next
    (hg : C.d = ordinaryGrade (ordinary γ)) (hε : C.ε = C.d)
    (hp : Partition (BMSZ.Orbit.orthogonal (ordinary γ)) xs)
    (a : Vacuum s t γ D.gradingSignature C.gradingSignature η ν)
    (hs : RootDensity.Valid (ordinary γ).dual D.gradingSignature.1 D.gradingSignature.2)
    (ht : RootDensity.Valid (ordinary γ) C.gradingSignature.1 C.gradingSignature.2)
    (hy : (Y,w) ∈ paired s (source D xs) (ordinary γ).dual η)
    (h : (associated A hρ).value (v ∘ ρ) ≤ Y) (hw : MultiplicityFree w) :
    let z := ((A.reduced (normal_source a)).associated hρ).value (v ∘ ρ)
    let p := MYD.formula (ordinary γ) xs D.gradingSignature C.gradingSignature z
    z ≤ w ∧ PairedPrediction U c J d r (ordinary γ) ν p ∧ MultiplicityFree p := by
  obtain ⟨hz,he,hf,hl⟩ := below_free A hρ ha hm ((Realizes.ordinary hg hε).dual c.dual)
    (normal_source a) (correction a) hy h hw
  exact ⟨he,ordinary_paired U c A J hρ ha hm hg hε hp a hs ht hl,
    hf.formula (paired_fibre A hz) _ _ _⟩

theorem star_next
    (hr : Realizes C b) (hq : quaternionic b) (hp : Partition (BMSZ.Orbit.orthogonal b) xs)
    (a : StarVacuum s t)
    (hs : RootDensity.Valid b.dual D.gradingSignature.1 D.gradingSignature.2)
    (ht : RootDensity.Valid b C.gradingSignature.1 C.gradingSignature.2)
    (hy : (Y,w) ∈ paired s (source D xs) b.dual 1)
    (h : (associated A hρ).value (v ∘ ρ) ≤ Y) (hw : MultiplicityFree w) :
    let z := ((A.reduced (star_normals a).1).associated hρ).value (v ∘ ρ)
    let p := MYD.formula b xs D.gradingSignature C.gradingSignature z
    z ≤ w ∧ PairedPrediction U c J d r b 1 p ∧ MultiplicityFree p := by
  obtain ⟨hz,he,hf,hl⟩ := below_free A hρ ha hm (hr.dual c.dual)
    (star_normals a).1 (star_correction a) hy h hw
  exact ⟨he,star_paired U c A J hρ ha hm hr hq hp a hs ht hl,
    hf.formula (paired_fibre A hz) _ _ _⟩

theorem ordinary_first
    (hg : C.d = ordinaryGrade (ordinary γ)) (hε : C.ε = C.d)
    (hp : Partition (BMSZ.Orbit.orthogonal (ordinary γ)) xs)
    (a : Vacuum s t γ D.gradingSignature C.gradingSignature η ν)
    (hs : RootDensity.Valid (ordinary γ).dual D.gradingSignature.1 D.gradingSignature.2)
    (ht : RootDensity.Valid (ordinary γ) C.gradingSignature.1 C.gradingSignature.2)
    (τ : PBP) (wp : PPSet) (δ : Bool)
    (hy : ((associated A hρ).value (v ∘ ρ),SectionTen.source (τ.cycle wp).realize δ)
      ∈ paired s (source D xs) (ordinary γ).dual η) :
    let p := MYD.formula (ordinary γ) xs D.gradingSignature
      C.gradingSignature (SectionTen.source (τ.cycle wp).realize δ)
    PairedPrediction U c J d r (ordinary γ) ν p ∧ MultiplicityFree p := by
  obtain ⟨he,hl⟩ := smaller_eq ((Realizes.ordinary hg hε).dual c.dual) (correction a)
    (normal_source a) hρ ha A hm τ wp δ hy
  have hf := (MultiplicityFree.realize (τ.cycle_multiplicity wp)).source δ
  exact ⟨he ▸ ordinary_paired U c A J hρ ha hm hg hε hp a hs ht hl,
    hf.formula (paired_fibre A hy) _ _ _⟩

theorem star_first
    (hr : Realizes C b) (hq : quaternionic b) (hp : Partition (BMSZ.Orbit.orthogonal b) xs)
    (a : StarVacuum s t)
    (hs : RootDensity.Valid b.dual D.gradingSignature.1 D.gradingSignature.2)
    (ht : RootDensity.Valid b C.gradingSignature.1 C.gradingSignature.2)
    (τ : PBP) (wp : PPSet) (δ : Bool)
    (hy : ((associated A hρ).value (v ∘ ρ),SectionTen.source (τ.cycle wp).realize δ)
      ∈ paired s (source D xs) b.dual 1) :
    let p := MYD.formula b xs D.gradingSignature
      C.gradingSignature (SectionTen.source (τ.cycle wp).realize δ)
    PairedPrediction U c J d r b 1 p ∧ MultiplicityFree p := by
  obtain ⟨he,hl⟩ := smaller_eq (hr.dual c.dual) (star_correction a)
    (star_normals a).1 hρ ha A hm τ wp δ hy
  have hf := (MultiplicityFree.realize (τ.cycle_multiplicity wp)).source δ
  exact ⟨he ▸ star_paired U c A J hρ ha hm hr hq hp a hs ht hl,
    hf.formula (paired_fibre A hy) _ _ _⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
