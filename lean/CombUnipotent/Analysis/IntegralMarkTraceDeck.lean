import CombUnipotent.Analysis.IntegralMarkTraceResult

/-! # The descended half-character including the metaplectic deck -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type*} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}
variable {xs : DualPart} (r : Reading s (C.momentRight D f) E η χ)
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hx : HasColumns (C.momentLeft D f) xs)
  (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
  (h : DualPart.RegularDescent xs (finrank ℂ W))

omit [FiniteDimensional ℂ W] in
theorem vacuum_deck (v : Vacuum s t .M w z η ν) (hk : t.rep k = 1) :
    t.vacuum k = ν k := by
  have hg : gradeDet C (t.rep k) 1 = 1 := detOn_id fun x _ ↦ by rw [hk]; rfl
  rw [v.cm (.inr rfl),hg,one_zpow,mul_one]

omit [FiniteDimensional ℂ W] in
theorem deck (d : Polarized.Compatible s u) (v : Vacuum s t .M w z η ν)
    (hk : t.rep k = 1) (m : s.Matches t f i k) (x : Output d t f) :
    actionAt d m x = ν k • x := by
  have h : s.Matches t f 1 k := by
    intro y
    rw [map_one,hk]
    rfl
  rw [independent d m h]
  obtain ⟨x,rfl⟩ := (moving (d.joint t f)).mkQ_surjective x
  obtain ⟨x,rfl⟩ := (multiple M (point (C.momentRight D f)).asIdeal).mkQ_surjective x
  rw [action_mk,d.fibre_mk,d.one,vacuum_deck v hk,map_one,mul_one,map_smul]

include hd hf hx hy h in
theorem lemma_8_23 (L : Line d (C.momentRight D f) χ) (ha : Admissible r γ)
    (v : Vacuum s t γ D.gradingSignature C.gradingSignature η ν) :
    Subsingleton (Output d t f) ∨
    (Nonempty (Output d t f ≃ₗ[ℂ] ℂ) ∧
    (∀ p ∈ central C (C.momentLeft D f), (∃ q, Joint C D f p q) ∧
      ∀ q, Joint C D f p q → vacuumTwice C D p q + weightTwice r γ q =
        tr (ad p) (central C (C.momentLeft D f))) ∧
    (γ = .M → ∀ k, t.rep k = 1 → ∀ i, (m : s.Matches t f i k) →
      ∀ x : Output d t f, actionAt d m x = ν k • x)) := by
  rcases subsingleton_or_nontrivial (Output d t f) with hs|hs
  · exact .inl hs
  refine .inr ⟨⟨L.outputEquiv t ((L.survives_iff t).mp hs)⟩,?_,?_⟩
  · intro p hp
    exact ⟨joint_lift hd hf (full_image hd h hx hy) hp,
      fun _ m ↦ m.lemma_8_23 r hd hf hx hy h ha⟩
  rintro rfl k hk i m
  exact deck d v hk m

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
