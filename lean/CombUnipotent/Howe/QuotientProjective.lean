import CombUnipotent.Howe.PacketProjective
import CombUnipotent.Howe.HilbertSlices

/-!
# Projective seminorms on a Schwartz quotient tensored with a second factor

First take a single open Schwartz quotient. The Hilbert quotient
operator controls all finite tensors through the unit ball of the
Hilbert dual, with constants independent of the number of terms.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter BMSZ.Howe
open BMSZ.Analysis.Heisenberg.Fourier
open scoped SchwartzMap InnerProductSpace

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]

theorem quotient_projective {d : ℕ} (q : 𝓢(E d,ℂ) →L[ℂ] Y)
    (h : Function.Surjective q) (ho : IsOpenMap q)
    (s : Seminorm ℂ (CompletedTensor Y X)) (hs : Continuous s) :
    ∃ (p : Seminorm ℂ X) (Q : Y →L[ℂ] Lp ℂ 2 (volume : Measure (E d × E d))) (C : ℝ),
      Continuous p ∧ 0 ≤ C ∧
      ∀ (n : ℕ) (y : Fin n → Y) (x : Fin n → X) (r : ℝ),
        (∀ L : Lp ℂ 2 (volume : Measure (E d × E d)) →L[ℂ] ℂ,
          ‖L‖ ≤ 1 → p (∑ i, L (Q (y i)) • x i) ≤ r) →
        s (∑ i, pureTensor (y i) (x i)) ≤ r * C := by
  obtain ⟨p,T,C,hp,hC,ht⟩ := packet_projective (gaussian d) (gaussian_unit d) q s hs
  obtain ⟨Q,ha⟩ := hilbert_lift q h ho T
  refine ⟨p,Q,C,hp,hC,fun n y x r hr ↦ ?_⟩
  have hl : Tendsto (fun ε : ℝ ↦ (r+ε)*C) (𝓝[>] 0) (𝓝 (r*C)) := by
    simpa only [id_eq,add_zero] using (((tendsto_const_nhds (x := r)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0)))).mul_const C)
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨f,hf,hf'⟩ := lifted_contraction x y p Q hr q T ha ε hε
  simpa only [hf] using ht n f x (r+ε) hf'

end BMSZ.Analysis.Heisenberg.Kernel
