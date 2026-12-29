import CombUnipotent.Annihilator.Defect

/-! # Finite tensor products preserve the PBW support bound -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module Wall BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open scoped Classical

variable {R 𝔤 : Type} [Ring R] [Algebra ℂ R] [AddCommGroup 𝔤] [Module ℂ 𝔤]
  {P : PBW 𝔤 R} {M N : Fibre R}

namespace FiniteTensor
variable (T : FiniteTensor P M N)

theorem covered : Covered (Image.levels P.filt T.matrix) T.filtration := by
  rintro n _ ⟨r,_,rfl⟩
  choose d hd using fun b : Fin T.n × Fin T.n ↦
    (Image.covered P.filt M.d (M.d (T.Δ r b.1 b.2))).mpr ⟨_,rfl⟩
  obtain ⟨m,hm⟩ := (Set.finite_range d).bddAbove
  exact ⟨m,⟨r,rfl⟩,fun i j ↦ (entries P M).mono (hm (Set.mem_range_self _)) (hd (i,j))⟩

theorem covered' : Covered T.filtration (Image.levels P.filt T.matrix) :=
  fun _ x h ↦ (Image.covered P.filt T.matrix x).mpr h.1

theorem noetherian : IsNoetherian (Poly P.filt.V) T.filtration.Gr := by
  have : IsNoetherian (Poly P.filt.V) (entries P M).Gr := Image.noetherian _ _
  exact isNoetherian_of_injective (LowerMap.joint T.entry) T.injective

theorem annihilates (p : Poly P.filt.V)
    (h : p • identity_symbol P.filt ∈ graded_ideal P.filt M.ann.asIdeal) (z : T.filtration.Gr) :
    p • z = 0 := by
  apply T.injective
  rw [map_smul,map_zero]
  funext i
  exact Image.kills P.filt M.d M.ann (fun r ↦
    mem.trans ⟨fun h ↦ LinearMap.ext h,fun h v ↦ DFunLike.congr_fun h v⟩) p h _

end FiniteTensor

/-- Apply the shift comparison on the same image with its two filtrations.
The exponent is independent of the chosen vector in the graded image. -/
theorem PBW.tensorSymbols (P : PBW 𝔤 R) : P.TensorSymbols := by
  intro M N T p h
  have h₁ := T.noetherian
  have h₂ := Image.noetherian P.filt T.matrix
  obtain ⟨k,hk⟩ := radical_comparison (F := Image.levels P.filt T.matrix)
    (G := T.filtration) rfl T.covered T.covered' p (T.annihilates p h)
  refine ⟨k,(Image.graded_zero_iff P.filt T.matrix N.ann T.kernel _).mp ?_⟩
  rw [map_smul]
  exact hk _

theorem PBW.tensorBound (P : PBW 𝔤 R) : P.TensorBound := P.tensor_bound P.tensorSymbols

theorem PBW.translation (T : P.Step M N) (U : P.Step N M) :
    P.av N = P.av M := PBW.translated P.tensorBound T U

end BMSZ.Counting.Continuation.AV
