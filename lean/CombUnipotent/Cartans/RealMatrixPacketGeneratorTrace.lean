import CombUnipotent.Cartans.RealMatrixPacketGenerators

/-! # The full character and decomposition from generator rules -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) (σ : Representation ℂ T.ambient V)
  (b : Basis T.Space ℂ V) (r : T.C → ℕ)

namespace GeneratorRules

variable {T σ b r} (D : T.GeneratorRules σ b r)

include D

theorem diagonal_weight (g : T.ambient) (x : T.Space) :
    T.entry σ b g x x = (T.row x.1).line.weight x.2 g := by
  by_cases hf : (T.row x.1).line.move g x.2 = x.2
  · obtain ⟨k,hk⟩ := ((T.row x.1).line.fixed _ _).mp hf
    have hm : T.shift g x = x := congrArg (Sigma.mk x.1) hf
    rw [Line.weight_fixed _ hk]
    have ht := D.returning (g := g) (x := x) (k := k) hk
    rwa [leading, hm] at ht
  · have hn : x ≠ T.shift g x := fun h ↦ hf (eq_of_heq (Sigma.mk.inj h.symm).2)
    rw [Line.weight_moved _ hf, D.triangular g x x le_rfl hn]

theorem character (g : T.ambient) :
    σ.character g = ∑ c : T.C, (T.row c).line.induced.character g := by
  let _ : ∀ c : T.C, Fintype (T.fullRow c).line.Points := fun _ ↦ Fintype.ofFinite _
  change LinearMap.trace ℂ V (σ g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  change _ = (T.fullRow c).line.induced.character g
  refine Eq.trans ?_ ((T.fullRow c).line.fixed_formula g).symm
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact D.diagonal_weight g ⟨c,x⟩

theorem decomposition : T.InducedDecomposition σ := by
  let _ := Module.Finite.of_basis b
  exact (T.induced_iff_character σ).mpr D.character

end GeneratorRules

theorem decomposition_iff_generators [FiniteDimensional ℂ V] :
    T.InducedDecomposition σ ↔
      ∃ (b : Basis T.Space ℂ V) (r : T.C → ℕ), Nonempty (T.GeneratorRules σ b r) := by
  constructor
  · rintro ⟨e⟩
    let b := T.sumBasis.map e.symm.toLinearEquiv
    have he (g : T.ambient) (x : T.Space) :
        ∃ u : ℂ, σ g (b x) = u • b (T.shift g x) ∧
          ∀ a : T.stab x.1, (T.row x.1).line.Returns x.2 g a → u = T.sign x.1 a := by
      obtain ⟨u,hu,ha⟩ := T.sum_basis_action g x
      refine ⟨u, ?_, ha⟩
      unfold b shift
      rw [Basis.map_apply, Basis.map_apply, ← map_smul, ← hu]
      exact (LinearMap.congr_fun (e.symm.1.2 g) _).symm
    refine ⟨b, fun _ ↦ 0, ⟨⟨Set.univ, Subgroup.closure_univ, ?_,
      fun _ ↦ Set.univ, fun _ ↦ Subgroup.closure_univ, ?_⟩⟩⟩
    · intro w _ x y _ hn
      obtain ⟨u,hu,_⟩ := he w x
      simp [entry, hu, hn]
    · intro i k _
      obtain ⟨u,hu,ha⟩ := he k.val (T.start i)
      rw [shift_base] at hu
      have hf := ((T.row i).line.fixed_origin k.val).mpr ⟨k,rfl⟩
      obtain ⟨l,hl⟩ := ((T.row i).line.fixed _ _).mp hf
      have hs : u = T.sign i k := by
        rw [ha l hl]
        exact ((T.row i).line.weight_fixed hl).symm.trans ((T.row i).line.origin_weight k)
      simp [entry, hu, hs]
  · rintro ⟨b,r,⟨D⟩⟩
    exact D.decomposition

end BMSZ.Counting.Cartans.OrbitTable
