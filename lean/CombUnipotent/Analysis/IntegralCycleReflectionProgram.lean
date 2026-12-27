import CombUnipotent.Analysis.IntegralCycleReflectionStep

/-! # Geometric prediction on the actual stage selected by a painted label -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open scoped Classical Fibres

variable {G H : Type} [Group G] [Group H] {S A : Stage} {x : ℕ} {xs : DualPart}
  {s : PolarOrbit.Cover G A.space} {t : PolarOrbit.Cover H S.space}
  {η : G →* ℂ} {ν : H →* ℂ} {γ : RootType}
  (B : Program S A) (hdual : A.sig.kind = S.sig.kind.dual)
  (L : Indexed s (source A.space B.orbit))
  (J : Indexed (dualCover t) (orbitRanks S.space B.orbit))
  {ρ : A.native.K → G} (hρ : Covers s ρ)
  {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (MvPolynomial ι ℂ)] [Algebra (Poly S.V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly A.V) (Poly S.V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly A.V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly A.V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly S.V) (MvPolynomial ι ℂ)]
  {aa : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {bb : TargetMove (Poly A.V) (Poly S.V) H aa}
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  (U : PolynomialActions s t β aa bb) (c : Polarized S.space A.space B.orbit α β)
  {M : Type} [AddCommGroup M] [Module (Poly A.V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly A.V) M] [IsNoetherian (Poly A.V) M]
  {v : G → M →+ M} {d : Polarized.Compatible s v} {r : ℕ}
  (ha : d.Algebraic) (hm : power M (input A.space B.orbit) r = ⊥)
  (hf : MultiplicityFree A.cycle)

include ha hm hf in
theorem program_input (hn : Normal s η) (hc : Correction s η)
    (hy : ((associated L hρ).value (v ∘ ρ),SectionTen.source A.cycle B.before)
      ∈ paired s (source A.space B.orbit) A.sig.kind η) :
    ((L.reduced hn).associated hρ).value (v ∘ ρ) = SectionTen.source A.cycle B.before ∧
      ∀ i < r, FibreData B.orbit (d.layer (preserves d B.orbit) i) := by
  obtain ⟨hp,_,hl⟩ := below_pair L (stage_kind A) hc hn hρ ha hm hy le_rfl
    (fun i ↦ (hf.source B.before).weak_le_one i)
  exact ⟨paired_unique L (stage_kind A) hc hp hy rfl,hl⟩

include hdual ha hm hf

theorem ordinary_program (hk : S.sig.kind = ordinary γ)
    (a : Vacuum s t γ A.space.gradingSignature S.space.gradingSignature η ν)
    (hy : ((associated L hρ).value (v ∘ ρ),SectionTen.source A.cycle B.before)
      ∈ paired s (source A.space B.orbit) A.sig.kind η) :
    PairedPrediction U c J d r S.sig.kind ν (predicted B) := by
  obtain ⟨he,hl⟩ := program_input B L hρ ha hm hf (normal_source a) (correction a) hy
  have hr := stage_kind S
  have hs := stage_valid A
  have ht := stage_valid S
  have hp := B.setup.part
  rw [hdual,hk] at hs
  rw [hk] at hr ht hp
  have hε : S.space.ε = S.space.d := by
    rw [hr.2,hr.1]
    cases γ <;> rfl
  have h := ordinary_paired U c L J hρ ha hm hr.1 hε hp a hs ht hl
  rw [he,A.native.matched.signature,S.native.matched.signature] at h
  rw [predicted,hk]
  exact h

theorem star_program (hq : quaternionic S.sig.kind)
    (a : StarVacuum s t)
    (hy : ((associated L hρ).value (v ∘ ρ),SectionTen.source A.cycle B.before)
      ∈ paired s (source A.space B.orbit) A.sig.kind 1) :
    PairedPrediction U c J d r S.sig.kind 1 (predicted B) := by
  obtain ⟨he,hl⟩ := program_input B L hρ ha hm hf (star_normals a).1 (star_correction a) hy
  have hs := stage_valid A
  rw [hdual] at hs
  have h := star_paired U c L J hρ ha hm (stage_kind S) hq B.setup.part a hs (stage_valid S) hl
  rw [he,A.native.matched.signature,S.native.matched.signature] at h
  exact h

section Actual

omit hdual ha hm hf

variable {I : Type*} [Fintype I] {P : Paths A.V A.G I}
  (hp : P.Doubles) (hmatrix : ∀ k, s.rep (ρ k) = (A.native.defining.data.rep k).val)
  {X : Smooth A} {p : Paint (x :: xs)} (T : InductionStep.Theta S X x)
  (ch : T.Characters p) (hs : p.Realizes S) (hA : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim)
  (hB : B = p.program hs hA hd)

include hp hmatrix ch hB in
theorem program_extension (hn : Normal s η) (hc : Correction s η)
    (h : RealizedPair L hρ P η X) :
    ∃ (F : Layers A.V X.E) (g : Layers.Good P A.native.K.subtype (⇑T.input) F)
      (v : G → F.Gr →+ F.Gr) (d : Polarized.Compatible s v) (r : ℕ),
      v ∘ ρ = g.compact ∧ d.Algebraic ∧ power F.Gr (input A.space B.orbit) r = ⊥ ∧
        ((associated L hρ).value (v ∘ ρ),SectionTen.source A.cycle B.before)
          ∈ paired s (source A.space B.orbit) A.sig.kind η := by
  obtain ⟨F,g,hg,hy⟩ := input_pair T L hρ hn hc hp hmatrix ch hs hA hd h
  obtain ⟨hN,⟨r,hr⟩,v,he,d,ha⟩ := valid_iff.mp hg
  refine ⟨F,g,v,d,r,he,ha,hr,?_⟩
  rw [he]
  rwa [← hB] at hy

include hp hmatrix ch hB

theorem ordinary_selected (hk : S.sig.kind = ordinary γ)
    (a : Vacuum s t γ A.space.gradingSignature S.space.gradingSignature η ν)
    (h : RealizedPair L hρ P η X) :
    ∃ (F : Layers A.V X.E) (g : Layers.Good P A.native.K.subtype (⇑T.input) F)
      (v : G → F.Gr →+ F.Gr) (d : Polarized.Compatible s v) (r : ℕ),
      v ∘ ρ = g.compact ∧ d.Algebraic ∧ power F.Gr (input A.space B.orbit) r = ⊥ ∧
      PairedPrediction U c J d r S.sig.kind ν (predicted B) := by
  obtain ⟨F,g,v,d,r,he,ha,hr,hy⟩ := program_extension B L hρ hp hmatrix T ch hs hA hd hB
    (normal_source a) (correction a) h
  have := Polarized.graded_noetherian g
  exact ⟨F,g,v,d,r,he,ha,hr,ordinary_program B T.descent.dual L J hρ U c ha hr
    (paint_free hA) hk a hy⟩

theorem star_selected (hq : quaternionic S.sig.kind)
    (a : StarVacuum s t) (h : RealizedPair L hρ P 1 X) :
    ∃ (F : Layers A.V X.E) (g : Layers.Good P A.native.K.subtype (⇑T.input) F)
      (v : G → F.Gr →+ F.Gr) (d : Polarized.Compatible s v) (r : ℕ),
      v ∘ ρ = g.compact ∧ d.Algebraic ∧ power F.Gr (input A.space B.orbit) r = ⊥ ∧
      PairedPrediction U c J d r S.sig.kind 1 (predicted B) := by
  obtain ⟨F,g,v,d,r,he,ha,hr,hy⟩ := program_extension B L hρ hp hmatrix T ch hs hA hd hB
    (star_normals a).1 (star_correction a) h
  have := Polarized.graded_noetherian g
  exact ⟨F,g,v,d,r,he,ha,hr,star_program B T.descent.dual L J hρ U c ha hr
    (paint_free hA) hq a hy⟩

end Actual

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
