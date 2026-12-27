import CombUnipotent.Analysis.SphericalRootsCoroot

/-! # Compact representatives of the simple reflections -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V} {χ ψ : Coord R.rank → ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  (h : Matched C R) (P : Simple R)

def swap (P : Simple R) : Equiv.Perm (Fin R.rank) :=
  match P with
  | .edge i j .. | .fork i j .. => Equiv.swap i j
  | _ => Equiv.refl _

def minus (P : Simple R) (i : Fin R.rank) (b : Bool) :=
  match P with
  | .edge .. => b
  | .fork j k .. => if i = j ∨ i = k then !b else b
  | .short j .. | .double j .. => if i = j then !b else b

def labels (P : Simple R) : Slots R ≃ Slots R :=
  Equiv.sumCongr
    (Equiv.mk
      (fun e ↦ (swap P e.1,e.2.1,minus P e.1 e.2.2))
      (fun e ↦ ((swap P).symm e.1,e.2.1,minus P ((swap P).symm e.1) e.2.2))
      (by rintro ⟨i,j,b⟩; simp; cases P <;> simp only [minus] <;> split_ifs <;> simp)
      (by rintro ⟨i,j,b⟩; simp; cases P <;> simp only [minus] <;> split_ifs <;> simp))
    (Equiv.refl _)

theorem reflect_index (t : Coord R.rank) (a : Slots R) :
    Weights.axis (P.reflect t) a = Weights.axis t (labels P a) := by
  rcases a with ⟨i,j,b⟩ | j
  · change Weights.pm _ b = Weights.pm (t (swap P i)) (minus P i b)
    cases P with
    | edge j k h | fork j k h =>
      have hj : j ≠ k := by omega
      by_cases hi : i = j
      · subst i
        cases b <;> simp [swap,minus,Weights.pm,Simple.reflect,Simple.v,Simple.α,point,hj]
      by_cases hk : i = k
      · subst i
        cases b <;> simp [swap,minus,Weights.pm,Simple.reflect,Simple.v,Simple.α,point,hj.symm]
      simp [swap,minus,Simple.reflect,Simple.v,point,hi,hk,Equiv.swap_apply_of_ne_of_ne]
    | short j last | double j last =>
      by_cases hi : i = j
      · subst i
        cases b <;> simp [swap,minus,Weights.pm,Simple.reflect,Simple.v,Simple.α,point]
        <;> ring
      simp [swap,minus,Simple.reflect,Simple.v,point,hi]
  rfl

omit [FiniteDimensional ℂ V] in
theorem reflection_eigen (H : Seed C R) (i) (t) :
    H.scale (P.reflect t) (H.D.b i) =
      (exp (Weights.axis t (labels P (H.spectrum.enum i))) : ℂ) • H.D.b i := by
  rw [H.scale_basis,Seed.weight,reflect_index]

theorem representative (H : Seed C R) (M : C.MatrixModel G) :
    ∃ u : M.compact, ∀ t, H.radial M t * u = (u:G) * H.radial M (P.reflect t) := by
  let v := P.reflect H.t
  let D : PositiveDiagonal (H.axis v) (Module.finrank ℂ V) :=
    ⟨H.D.b,H.weight v,fun _ ↦ exp_pos _,H.scale_basis v⟩
  let E : PositiveDiagonal (H.axis H.t) (Module.finrank ℂ V) :=
    ⟨H.D.b,H.weight H.t,fun _ ↦ exp_pos _,H.scale_basis H.t⟩
  let d : Weights.Spectrum R.copies R.zeroWeights H.t D.d :=
    ⟨H.spectrum.enum.trans (labels P),fun i ↦ congrArg exp (reflect_index P H.t (H.spectrum.enum i))⟩
  let e : Weights.Spectrum R.copies R.zeroWeights H.t E.d :=
    ⟨H.spectrum.enum,fun _ ↦ rfl⟩
  obtain ⟨k,hk,he⟩ := Conjugacy.compact_conjugate D (H.axis_inv v) (H.axis_inv H.t)
    (Conjugacy.similar_of_spectrum D E d e)
  let u : M.compact := ⟨M.rep.symm k,by rw [M.mem_compact,M.rep.apply_symm_apply]; exact hk⟩
  refine ⟨u,fun t ↦ ?_⟩
  apply M.rep.injective
  have hu : M.rep u = k := M.rep.apply_symm_apply _
  rw [map_mul,map_mul,hu,Seed.radial,Seed.radial,M.rep.apply_symm_apply,M.rep.apply_symm_apply]
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply H.D.b.ext
  intro i
  change H.scale t (k.val (H.D.b i)) = k.val (H.scale (P.reflect t) (H.D.b i))
  rw [reflection_eigen,map_smul]
  refine transport_eigen (p := (exp (Weights.axis H.t (labels P (H.spectrum.enum i))) : ℂ)) H.D.b (H.scale H.t) (H.scale t)
    (fun j ↦ (H.weight H.t j:ℂ)) (fun j ↦ (H.weight t j:ℂ))
    (H.scale_basis _) (H.scale_basis _) ?_ ?_
  · intro j hj
    unfold Seed.weight at hj ⊢
    rw [axis_eq H.regular (exp_injective (Complex.ofReal_injective hj)) t]
  have hy := congrArg (fun g : C.realGroup ↦ g.val (H.D.b i)) he.symm
  change H.scale H.t (k.val (H.D.b i)) = k.val (H.scale (P.reflect H.t) (H.D.b i)) at hy
  rwa [reflection_eigen,map_smul] at hy

end BMSZ.Analysis.Positive.ClassicalRoots.Native
