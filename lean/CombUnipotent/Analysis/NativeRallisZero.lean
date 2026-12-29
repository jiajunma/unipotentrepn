import CombUnipotent.Analysis.NativeRallisHowe
import CombUnipotent.Analysis.IntegralTenZero

/-!
# The zero source at the lower endpoint in JAMS 7.9(d)

At an endpoint every quotient class is a scalar multiple of one vector.
This argument applies before any family of induction data is supplied.
It requires neither of the ordinary Howe hypotheses.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
open Theory Theory.GoodIntegral Theory.WavefrontRow.Incidence
open Symplectic Symplectic.Two Heisenberg QuotientDual Sharp BMSZ.Analysis.SectionTen.Moment
open OscillatorChoice.Rallis
attribute [local instance] Two.model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {S A U R : ClassicalGroup} {l m n k κ : ℕ}
  (d : Diagram S A U R l m n) (p : Block.StandardDiagram d)
  (h : Appears S.sig A.sig U.sig k κ)

include d h in
theorem zero_scalar_source (hz : S.sig.dim = 0) :
    S.sig.kind = .Cstar ∧ k = 2 ∧ n = 0 := by
  obtain ⟨D⟩ := d.rallis_plane h
  obtain ⟨c,a⟩ := SiegelDistribution.aligned D d.D₀.howe d.D₀.basis
  refine ⟨?_,?_,by rw [position_dimension a,hz,mul_zero]⟩
  · rcases h with ⟨hs,_⟩ | ⟨_,_,_,ht,_⟩
    · have := hs.size
      omega
    exact ht
  rcases h with ⟨hs,_⟩ | ⟨_,_,_,_,he,he'⟩
  · have := hs.size
    omega
  omega

include d h in
theorem zero_scalar_line (hz : S.sig.dim = 0) :
    ∃ q : ℂ →ₗ[ℂ] Space d.ambient, Function.Surjective q := by
  have hm : Nonempty (Model n ≃L[ℂ] ℂ) := by
    rw [(d.zero_scalar_source h hz).2.2]
    exact model_zero
  obtain ⟨e⟩ := hm
  let N := relations (Symplectic.source d.ambient)
  exact ⟨N.mkQ.comp e.symm.toLinearEquiv.toLinearMap,N.mkQ_surjective.comp e.symm.surjective⟩

include h in
theorem zero_scalar_admissible (hz : S.sig.dim = 0) :
    Admissible R.dk R.native.K.subtype (residual d.ambient) := by
  obtain ⟨q,hq⟩ := d.zero_scalar_line h hz
  have : Module.Finite ℂ (Space d.ambient) := Module.Finite.of_surjective q hq
  have hf : CountableTypes R.native.K.subtype (residual d.ambient) :=
    ⟨fun _ ↦ ⊤,fun _ ↦ inferInstance,fun _ _ ↦ ⟨0,Submodule.mem_top⟩⟩
  exact InductionStep.admissible (complete _) (inverse_compact _)
    (hf.irreducible (complete _))

include p h in
theorem zero_scalar_simple (hz : S.sig.dim = 0) :
    (Germs.action (residual d.ambient)).Simple := by
  refine ⟨⟨_,_,d.scalar_nonzero p h⟩,?_⟩
  obtain ⟨q,hq⟩ := d.zero_scalar_line h hz
  intro M _ _
  rcases IsSimpleOrder.eq_bot_or_eq_top (M.comap q) with hM | hM
  · left
    apply bot_unique
    intro x hx
    obtain ⟨z,rfl⟩ := hq x
    have he : z ∈ M.comap q := hx
    rw [hM,Submodule.mem_bot] at he
    rw [he,map_zero]
    exact Submodule.zero_mem _
  right
  apply top_unique
  intro x _
  obtain ⟨z,rfl⟩ := hq x
  exact (show z ∈ M.comap q from hM.symm ▸ Submodule.mem_top)

variable {L : LocalData} [LocalAssumptions L]
  (hd : 0 < S.sig.dim → (d.scalarPair p).howePair ∈ L.howePairs)

include hd h in
theorem rallis_admissible :
    Admissible R.dk R.native.K.subtype (residual d.ambient) := by
  rcases Nat.eq_zero_or_pos S.sig.dim with hz|hz
  · exact d.zero_scalar_admissible h hz
  exact d.scalar_admissible p (hd hz)

include hd in
theorem rallis_simple_unitary :
    (Germs.action (residual d.ambient)).Simple ∧
      Positive.UnitaryForm (fun g ↦ residual d.ambient g) (Average.haar d h) := by
  rcases Nat.eq_zero_or_pos S.sig.dim with hz|hz
  · exact ⟨d.zero_scalar_simple p h hz,Orbital.haar_unitary h (OscillatorChoice.phases p)
      (Classical.choice (d.rallis_plane h)) (d.zero_scalar_admissible h hz)⟩
  exact d.lemma_7_9_e p h (LocalAssumptions.howeClosure _ (hd hz))
    (LocalAssumptions.howeBilinear _ (hd hz))

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
