import CombUnipotent.AC.Annihilator
import CombUnipotent.AC.Full

/-! # JAMS Lemma 8.5 for actual orbit closures

Only the polynomial ring of the finite-dimensional polarization is required to
be Noetherian. In particular there is no coherence hypothesis on the input.
-/

noncomputable section

namespace BMSZ.AC

open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {xs ys : DualPart}

omit [FiniteDimensional ℂ V] in
theorem slice_zero {y : Module.End ℂ V}
    (h : ∀ p ∈ sliceIdeal Q ys, ev y p = 0) : y ∈ shapeClosure Q ys := by
  let := Zariski.topology (Module.End ℂ V)
  have hc : IsClosed (shapeClosure Q ys) := isClosed_closure
  by_contra hn
  obtain ⟨f,hf,he,hm⟩ := hc.isOpen_compl y hn
  obtain ⟨p,hp⟩ := write_poly hf
  apply he
  rw [← hp]
  apply h
  intro z _ hz
  rw [hp]
  by_contra hne
  exact hm z hne hz

namespace Model

variable (Z : Model s t α β b)
  (hi : P.momentRight Q ⁻¹' shapeClosure Q ys ⊆ P.momentLeft Q ⁻¹' shapeClosure P xs)

omit [FiniteDimensional ℂ V] in
include hi Z in
theorem transport : ∃ l, Transport (Pol ι) (sliceIdeal Q ys) (sliceIdeal P xs) l := by
  apply Transport.of_radical _ (Ideal.fg_of_isNoetherianRing _)
  rw [Z.src,Z.tgt,← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
    Ideal.map_le_iff_le_comap]
  intro p hp
  apply Ideal.mem_comap.mpr
  apply MvPolynomial.mem_vanishingIdeal_iff.mpr
  intro z hz
  rw [pullback_eval,Z.chart.adj]
  have hz' : β z ∈ P.polarization Q := by rw [← Z.onto]; exact ⟨z,rfl⟩
  apply hp _ (P.momentLeft_mem_p Q Z.chart.dual _ hz')
  apply hi
  apply slice_zero
  intro r hr
  have e := MvPolynomial.mem_zeroLocus_iff.mp hz _ (Ideal.mem_map_of_mem _ hr)
  rw [pullback_eval,Z.chart.adj] at e
  exact e

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)]

omit [FiniteDimensional ℂ V] in
include hi Z in
/-- Lemma 8.5, first assertion, uniformly in the equivariant module. -/
theorem lemma_8_5 :
    ∃ l, ∀ {M : Type} [AddCommGroup M] [Module (Poly V) M] (u : G → M →+ M) (n : ℕ),
      power M (sliceIdeal Q ys) n = ⊥ →
        power (Theta (Poly V) (Poly W) a u) (sliceIdeal P xs) (l*n) = ⊥ := by
  obtain ⟨l,hl⟩ := Z.transport hi
  refine ⟨l,fun {M} _ _ u n hn ↦ ?_⟩
  exact Image.bounded _ hl (diagonal (Poly V) (Poly W) a u).mkQ_surjective hn

variable [IsScalarTower ℂ (Poly V) (Pol ι)] [IsScalarTower ℂ (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) ℂ (Pol ι)]

include hi in
/-- Graded form of the second assertion. Conversion on each side to an
annihilator variety is precisely the separate comparison in Lemma 8.2. -/
theorem graded_bounded (M : HC s X) (hs : Sheet s)
    {F : Layers V X} (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    {n : ℕ} (hm : power F.Gr (sliceIdeal Q ys) n = ⊥) :
    ∃ T : Layers W (Z.Full M), Good T (Z.K M) ∧
      (∀ v, T.act v = Z.D M (HC.direction P v)) ∧
      ∃ j, power T.Gr (sliceIdeal P xs) j = ⊥ := by
  obtain ⟨l,hl⟩ := Z.transport hi
  obtain ⟨hT,hf,_⟩ := Z.lift_good M hs hF ha
  exact ⟨_,hT,fun _ ↦ rfl,l*n,Image.bounded _ hl (ThetaQuotient.of_map hf).onto hm⟩

end Model
end BMSZ.AC
