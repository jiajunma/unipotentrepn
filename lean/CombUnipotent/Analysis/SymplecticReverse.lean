import CombUnipotent.Analysis.SymplecticRallis

/-! # Lemma 7.10 on the actual inner average of the reverse order -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

variable {l m n : ℕ} {G H L Y : Type*}
  [Group G] [Group H] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
  {K K' K₀ : Type*} [TopologicalSpace K] [TopologicalSpace K'] [TopologicalSpace K₀]
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {u : Y → Coord U.rank} {s : L → Coord R.rank}
  {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}
open Real (exp)
open QuotientDual ActualMargins

variable [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ} {μ : ℝ}
  {π : G →* (E →L[ℂ] E)} {J : Pairing E V}

namespace Two

attribute [local instance] model_poly CompletedTensor.polynormable

open Heisenberg.TensorIdentification

variable [MeasurableSpace L] {Ξ₀ : Coord R.rank → ℝ}
  (X : Product l m ≃L[ℂ] Model n)
  {j : G →* L} {ι : Y →* L} (hsplit : Splits X O B C j ι)

variable {α β γ : Type*} (d : RadialPolynomial.Geometry t α)
  (d' : RadialPolynomial.Geometry r β) (d₀ : RadialPolynomial.Geometry s γ)


variable {F : Realization B C O dh dg S T U R t r u s Ξ Ξ' Ξ₀}
  (N : Normalization F j ι)
  (Z : Averages dh dg π J B C S T U t r μ Ξ')
  (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t))

omit [MeasurableSpace L] in
theorem Normalization.positive (hb : R.p = R.q) (N : Normalization F j ι) (h : H) :
    ∃ t : ℝ, 0 < t ∧ O.vacuum (1,h) = t := by
  apply Axis.vacuum_positive O F.middle.data.rep (fun _ ↦ N.fixed hb)
    F.doubled.basis N.middle _ h
  intro g x z
  simpa only [map_one] using F.doubled.implements (1,g) x z

omit [MeasurableSpace L] in
theorem Normalization.on_fibre (hb : R.p = R.q) (N : Normalization F j ι) {g h : H}
    (he : F.middle.data.rep g = F.middle.data.rep h) :
    source O g = source O h := by
  have hp (u : H) : (O.atPoint (1,u)).Positive := by
    obtain ⟨v,hv,hh⟩ := N.positive hb u
    rw [Oscillator.vacuum_eq] at hh
    exact ⟨v,hv,hh⟩
  ext1 x
  apply Implementer.unique_pos _ _ _ (hp g) (hp h)
  intro p
  obtain ⟨y,z,rfl⟩ := point_surj p
  rw [F.doubled.implements,F.doubled.implements]
  simp only [he]

include hsplit D Z in
theorem Averages.vacuum_integrable : Integrable (fun h ↦ O.vacuum (1,h)) dh := by
  let v := Vacuum.vector n
  have ha := (Z.I.target.step 1).absolute (X.symm v) ((dual X).symm v)
  simp_rw [← Z.I.direct_sum_coeff D hsplit.first,map_one,coeff_apply,
    ContinuousLinearEquiv.apply_symm_apply] at ha
  exact ha

omit [MeasurableSpace L] in
theorem Realization.trivial {k : ℕ} (F : Realization B C O dh dg S T U R t r u s Ξ Ξ' Ξ₀)
    (hm : Positive.Member S.kind k S.dim) (he : (R.dim:ℝ) = S.kind.doubled k) :
    Convergent d S.kind.mult (S.kind.nu S.dim + S.kind.extra) R.dim Ξ
      (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ) := by
  have ht : S.kind.nu S.dim + S.kind.extra - R.dim < -S.kind.nu S.dim := by
    rw [he]
    have h := Positive.margin hm
    cases e : S.kind <;> simp [e,Positive.source,Kind.nu,Kind.extra] at h ⊢ <;> exact h
  have hc : 0 ≤ S.kind.mult := by
    have h := S.kind.alpha_pos
    unfold Kind.alpha at h
    linarith
  refine ⟨_,ht,fun _ ↦ 1,normSeminorm ℂ ℂ,normSeminorm ℂ ℂ,fun _ ↦ zero_lt_one,
    (RadialPolynomial.definition_6_5 d (fun r ↦ (F.spherical.pos r).le) _).mpr
      ⟨fun _ ↦ 1,trivial_bounded hc (sq_nonneg _) F.spherical,fun _ ↦ le_rfl⟩,
    continuous_norm,continuous_norm,?_⟩
  intro _ x y
  change ‖x*y‖ ≤ ‖x‖ * ‖y‖ * 1
  rw [norm_mul,mul_one]

open StarExact

structure Identified
    (hsplit : Splits X O B C j ι)
    (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t))
    (d : RadialPolynomial.Geometry t α) (Ξ : Coord S.rank → ℝ) : Prop where
  over : Convergent d S.kind.mult (S.kind.nu S.dim + S.kind.extra) R.dim Ξ
    (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ)
  absolute : Integrable (fun h ↦ O.vacuum (1,h)) dh
  nonzero : Rallis.projection (Z.I.target.form 1) X (Vacuum.vector n) ≠ 0
  stage : Stage (source O) (target O).act (Rallis.projection (Z.I.target.form 1) X)
    (Z.I.ambient D hsplit.first (laws X O j)).left
  iso : ∃ e : (Model n ⧸ relations (source O)) ≃L[ℂ] Z.I.target.Left 1,
    (∀ z, e ((relations (source O)).mkQ z) = (Z.I.target.form 1).ker.mkQ (X.symm z)) ∧
    ∀ g z, e (trivialFull O g z) = (Z.I.ambient D hsplit.first (laws X O j)).left g (e z)

include N in
theorem lemma_7_10 [MeasurableMul H] [dh.IsMulRightInvariant]
    {k : ℕ} (hm : Positive.Member S.kind k S.dim) (he : (R.dim:ℝ) = S.kind.doubled k)
    (hb : R.p = R.q) (hn : dh ≠ 0) (hi : Positive.Irreducible (trivialFull O)) :
    Identified X Z hsplit D d Ξ := by
  have ha := Z.vacuum_integrable X hsplit D
  have hp := N.positive hb
  have hA := Z.I.ambient D hsplit.first (laws X O j)
  have hst := Rallis.stage _ hA hn ha hp hi
  exact ⟨F.trivial d hm he,ha,Rallis.nonzero _ hA hn ha hp,hst,hst.iso (commutes O)⟩


end Two
end BMSZ.Analysis.Symplectic
