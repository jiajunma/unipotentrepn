import CombUnipotent.Analysis.SphericalRootsReduction

/-! # Rank-one rows with no extra input for a native classical space -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V} {χ ψ : Coord R.rank → ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  (h : Matched C R) (P : Simple R)

variable [IsTopologicalGroup G] (hn : M.Native)

include h hn in
theorem meets : Meets M.compact := by
  rintro S hc ⟨g,hg⟩
  obtain ⟨k,l,t,_,rfl⟩ := h.seed.decomposes M h.fits g
  let A := axis M h.seed hn
  let f : ℝ → G := fun s ↦ (k:G) * A.a (s • t) * l
  have hf : Continuous f := (continuous_const.mul (A.cont.comp
    (continuous_id.smul continuous_const))).mul continuous_const
  have he : (1:ℝ) ∈ f ⁻¹' S := by
    change (k:G) * A.a ((1:ℝ) • t) * l ∈ S
    rw [one_smul]
    exact hg
  have hz : (0:ℝ) ∈ f ⁻¹' S := by rw [(hc.preimage hf).eq_univ ⟨1,he⟩]; exact Set.mem_univ _
  change (k:G) * A.a ((0:ℝ) • t) * l ∈ S at hz
  rw [zero_smul,A.zero,mul_one] at hz
  exact ⟨k*l,hz⟩

variable [T2Space G]

def triangular : ANCoordinates (axis M h.seed hn).B M.compact := by
  have : SecondCountableTopology G := by
    let I := Fin (Module.finrank ℂ V)
    have : SecondCountableTopology (Matrix I I ℂ) := by
      change SecondCountableTopology (I → I → ℂ)
      infer_instance
    exact hn.secondCountableTopology
  have : CompactSpace M.compact :=
    isCompact_iff_compactSpace.mp (hn.compact R h.fits)
  exact (adapted M (basis h) hn (h.orthogonalFrame h.seed M hn)).product
    (path M (basis h) hn (order R)) (sorted R) (fun _ hg ↦ hg) (meets h hn)

theorem rows : Rows h hn := by
  have : Small.{0} G := small_of_injective (mat_injective M)
  intro Q
  obtain ⟨r,er⟩ := representative Q h.seed M
  let D := place Q
  let I := triangular h hn
  exact ⟨D,r,er,⟨D.slice (nativeGerm h hn) I r er (sorted R) (reduction h Q hn I)⟩⟩

def ofComponents (hc : Components (M := M) h) : Setup M R :=
  ofRows h hn (rows h hn) hc

def connected [ConnectedSpace G] : Setup M R := ofConnectedRows h hn (rows h hn)


end BMSZ.Analysis.Positive.ClassicalRoots.Native
