import CombUnipotent.LeviExtension.ColumnPieces
import CombUnipotent.LeviExtension.AxisBlock

/-! # Extracting the spanning columns without a prescribed choice of lifts -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Columns

open MvPolynomial Punctured
variable {ι : Type} {r : ι → ℕ} {A : Submodule Plane (ι → Plane)}

abbrev t : Plane := X 0
abbrev s : Plane := X 1

/-- Preimages at either axis point. The power and the chosen block may
depend on the individual vector. -/
theorem lifts_at_point {a b : Plane} (h : Covers a b A) (p : Fin 2 → ℂ)
    (ha : eval p a = 1) (hb : eval p b = 0) (w : ι → ℂ) :
    ∃ v ∈ A, (fun i ↦ eval p (v i)) = w := by
  obtain ⟨n,z,hz⟩ := h.power (fun i ↦ C (w i))
  refine ⟨_,hz,?_⟩
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,map_pow,
    eval_C,ha,hb,one_pow,one_mul,zero_mul,sub_zero]

/-- Every homogeneous component of every element of the chosen lattice
is an available column. -/
def columns (r : ι → ℕ) (A : Submodule Plane (ι → Plane)) : Matrix ι (A × ℕ) Plane :=
  Matrix.of fun i j ↦ piece r j.2 j.1.val i

theorem columns_graded : Graded r Prod.snd (columns r A) :=
  fun i j ↦ component_degree (r i) j.2 (j.1.val i)

theorem columns_mem (h : GradedBlock r A) (j : A × ℕ) : (columns r A).col j ∈ A :=
  h _ j.1.prop _

theorem span_point [Fintype ι] {a b : Plane} (h : Covers a b A) (p : Fin 2 → ℂ)
    (ha : eval p a = 1) (hb : eval p b = 0) :
    Submodule.span ℂ (Set.range ((columns r A).map (eval p)).col) = ⊤ := by
  apply top_unique
  intro w _
  obtain ⟨v,hv,rfl⟩ := lifts_at_point h p ha hb w
  obtain ⟨N,hN⟩ := piece_sum r v
  let B := (columns r A).map (eval p)
  have he : (fun i ↦ eval p (v i)) =
      ∑ k ∈ Finset.range N, B.col (⟨v,hv⟩,k) := by
    funext i
    have hi := congrFun hN i
    rw [Finset.sum_apply] at hi
    rw [← hi,map_sum,Finset.sum_apply]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨_,rfl⟩

theorem span_symbol [Fintype ι] (h : Covers s t A) :
    Submodule.span ℂ (Set.range ((columns r A).map (eval ![0,1])).col) = ⊤ :=
  span_point h _ (by simp [s]) (by simp [t])

theorem span_inducing [Fintype ι] (h : Covers t s A) :
    Submodule.span ℂ (Set.range ((columns r A).map (eval ![1,0])).col) = ⊤ :=
  span_point h _ (by simp [t]) (by simp [s])

end BMSZ.Theory.LeviExtension.Columns
