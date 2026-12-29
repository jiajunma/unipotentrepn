import CombUnipotent.Annihilator.ImageGraded

/-!
# The entry filtration on the image of the tensor coproduct

Work in matrices over the algebra of operators on M. Acting on each entry
avoids a choice of lifts in the quotient by its two-sided annihilator.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module Wall BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open scoped Classical

variable {R 𝔤 : Type} [Ring R] [Algebra ℂ R] [AddCommGroup 𝔤] [Module ℂ 𝔤]
  {P : PBW 𝔤 R} {M N : Fibre R}

namespace FiniteTensor
variable (T : FiniteTensor P M N)

/-- The defining condition extends to every element of filtration degree
at most one, including the constant term. -/
theorem affine (r : R) (hr : r ∈ P.filt.V) (i j : Fin T.n) :
    ∃ c : ℂ, T.Δ r i j = (if i = j then r else 0) + algebraMap ℂ R c := by
  have hv := P.span.le hr
  clear hr
  induction hv using Submodule.span_induction with
  | mem r h =>
    rcases h with rfl | ⟨X,rfl⟩
    · exact ⟨0,by simp [Matrix.one_apply]⟩
    · exact T.degree X i j
  | zero => exact ⟨0,by simp⟩
  | add r s _ _ h k =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := k
    refine ⟨a+b,?_⟩
    rw [map_add,Matrix.add_apply,ha,hb,map_add]
    split <;> abel
  | smul a r _ h =>
    obtain ⟨c,hc⟩ := h
    refine ⟨a*c,?_⟩
    rw [map_smul,Matrix.smul_apply,hc,smul_add,Algebra.smul_def a (algebraMap ℂ R c),map_mul]
    split <;> simp

abbrev Mat (T : FiniteTensor P M N) := Matrix (Fin T.n) (Fin T.n) (Module.End ℂ M.V)

/-- This algebra map has kernel Ann(N). -/
def matrix : R →ₐ[ℂ] T.Mat := M.d.mapMatrix.comp T.Δ

theorem kernel (r : R) : r ∈ N.ann ↔ T.matrix r = 0 := by
  rw [T.tensor.entries]
  constructor
  · intro h
    exact Matrix.ext fun i j ↦ LinearMap.ext (mem.mp (h i j))
  · intro h i j
    exact mem.mpr fun v ↦ congrArg (fun x : T.Mat ↦ x i j v) h

abbrev entries (P : PBW 𝔤 R) (M : Fibre R) := Image.levels P.filt M.d

/-- Use the entry conditions inside the actual image of the tensor action. -/
def space (n : ℕ) : Submodule ℂ T.Mat where
  carrier := {x | x ∈ T.matrix.toLinearMap.range ∧
    ∀ i j, x i j ∈ (entries P M).space n}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ ↦ Submodule.zero_mem _⟩
  add_mem' h k := ⟨Submodule.add_mem _ h.1 k.1,
    fun i j ↦ Submodule.add_mem _ (h.2 i j) (k.2 i j)⟩
  smul_mem' c _ h := ⟨Submodule.smul_mem _ c h.1,
    fun i j ↦ Submodule.smul_mem _ c (h.2 i j)⟩

/-- The correction term is a linear combination of entries of x. -/
theorem lower (r : R) (hr : r ∈ P.filt.V) (n : ℕ) (x : T.Mat) (hx : x ∈ T.space n)
    (i j : Fin T.n) :
    (T.matrix r * x) i j - M.d r * x i j ∈ (entries P M).space n := by
  choose c hc using T.affine r hr i
  have he (k : Fin T.n) :
      T.matrix r i k * x k j = (if i = k then M.d r * x k j else 0) + c k • x k j := by
    change M.d (T.Δ r i k) * x k j = _
    rw [hc,map_add,add_mul,M.d.commutes,← Algebra.smul_def]
    split <;> simp
  rw [Matrix.mul_apply]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    add_sub_cancel_left]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hx.2 k j)

/-- The full matrix action raises the entry filtration by at most one. -/
theorem step (r : R) (hr : r ∈ P.filt.V) (n : ℕ)
    (x : T.Mat) (hx : x ∈ T.space n) : T.matrix r * x ∈ T.space (n+1) := by
  constructor
  · obtain ⟨s,hs⟩ := hx.1
    exact ⟨r*s,by rw [← hs]; exact map_mul T.matrix _ _⟩
  intro i j
  have h := (entries P M).mono (Nat.le_succ _) (T.lower r hr n x hx i j)
  have k : M.d r * x i j ∈ (entries P M).space (n+1) := by
    obtain ⟨s,hs,he⟩ := hx.2 i j
    exact ⟨r*s,raise P.filt r hr n s hs,by rw [← he]; exact map_mul M.d _ _⟩
  simpa only [sub_add_cancel] using Submodule.add_mem _ h k

def filtration : Layers P.filt.V T.Mat where
  space := T.space
  start := by
    apply bot_unique
    intro x h
    change x = 0
    exact Matrix.ext fun i j ↦ (show x i j = 0 from (entries P M).start.le (h.2 i j))
  mono _ _ h _ hx := ⟨hx.1, fun i j ↦ (entries P M).mono h (hx.2 i j)⟩
  act := Image.left P.filt T.matrix
  step a := T.step _ ((coordinates P.filt).choose a).prop
  bracket a b n x hx := by
    let r := (coordinates P.filt).choose a
    let s := (coordinates P.filt).choose b
    change T.matrix r.val * (T.matrix s.val * x) -
      T.matrix s.val * (T.matrix r.val * x) ∈ T.space (n+1)
    rw [← mul_assoc,← mul_assoc,← sub_mul,← map_mul,← map_mul,← map_sub]
    exact T.step _ (P.filt.commutator _ r.prop _ s.prop) n x hx

def entry (i : Fin T.n × Fin T.n) : LowerMap T.filtration (entries P M) where
  p := Matrix.entryLinearMap ℂ _ i.1 i.2
  level _ _ h := h.2 _ _
  lower a n x h := T.lower _ ((coordinates P.filt).choose a).prop n x h _ _

theorem injective : Function.Injective (LowerMap.joint T.entry) :=
  LowerMap.joint_injective _ fun _ _ h e ↦ ⟨h.1,fun i j ↦ e (i,j)⟩

end FiniteTensor
end BMSZ.Counting.Continuation.AV
