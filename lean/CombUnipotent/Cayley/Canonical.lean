import CombUnipotent.Cayley.RowFactors

/-! # Intrinsic uniqueness of the multiplicity form in (9.6) and the signatures in (9.8) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ} {l : ℕ} {t : Normal C}
open Analysis
variable {s : Kind}

structure Factors (t : Normal C) (n : ℕ) (B : LinearMap.BilinForm ℂ (Mult t n))
    (J : Mult t n →ₗ⋆[ℂ] Mult t n) (L : Module.End ℂ (Mult t n)) : Prop where
  form : ∀ f g : Mult t n, ∀ u v : Std n, C.B (f.val u) (g.val v) = B f g * (space n).B u v
  real : ∀ f : Mult t n, ∀ u : Std n, C.J (f.val u) = (J f).val ((space n).J u)
  cartan : ∀ f : Mult t n, ∀ u : Std n, C.L (f.val u) = (L f).val ((space n).L u)

theorem Factors.unique {B B' : LinearMap.BilinForm ℂ (Mult t n)}
    {J J' : Mult t n →ₗ⋆[ℂ] Mult t n} {L L' : Module.End ℂ (Mult t n)}
    (h : Factors t n B J L) (k : Factors t n B' J' L') :
    B = B' ∧ J = J' ∧ L = L' := by
  refine ⟨?_,?_,?_⟩
  · apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro g
    let x : Std n := bin 0
    have hn := (space n).pos x (bin_ne _)
    have hz : (space n).B ((space n).L x) ((space n).J x) ≠ 0 := by
      intro e
      simp [e] at hn
    exact mul_right_cancel₀ hz ((h.form f g _ _).symm.trans (k.form f g _ _))
  · apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    obtain ⟨x,rfl⟩ := (space n).J_surjective u
    exact (h.real f x).symm.trans (k.real f x)
  · apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    have hu := (h.cartan f ((space n).L ((space n).d • u))).symm.trans (k.cartan f _)
    rwa [ClassicalSpace.L_sq,smul_smul,ClassicalSpace.d_sq,one_smul] at hu

/-- Including both type signs fixes the record even in dimension zero. -/
structure IsRow (t : Normal C) (s : Kind) (n : ℕ) (D : ClassicalSpace (Mult t n)) : Prop
    extends RowType D s n, Factors t n D.B D.J D.L

theorem IsRow.unique {D D' : ClassicalSpace (Mult t n)}
    (h : IsRow t s n D) (k : IsRow t s n D') : D = D' := by
  have hd := mul_right_cancel₀ (show (-1 : ℂ)^n ≠ 0 by simp) (h.dot.trans k.dot.symm)
  have hq := h.square.trans k.square.symm
  rw [hd] at hq
  have he := mul_right_cancel₀ (show D'.d ≠ 0 from fun he ↦ by
    have := D'.d_sq; simp [he] at this) hq
  obtain ⟨hb,hj,hl⟩ := h.toFactors.unique k.toFactors
  cases D
  cases D'
  simp only [ClassicalSpace.mk.injEq] at *
  exact ⟨he,hd,hb,hj,hl⟩

theorem Model.isRow (P : Model t l) (hs : RowType C s 0) (i : Fin l) :
    IsRow t s i.val (P.rowSpace i) :=
  ⟨P.rowType hs i,P.form i,P.real i,P.cartan i⟩

variable [FiniteDimensional ℂ V]

theorem equation_9_8 (t : Normal C) (hs : RowType C s 0) (n : ℕ) :
    ∃! D, IsRow t s n D := by
  obtain ⟨k,hk⟩ := t.raising
  obtain ⟨P⟩ := model_exists hs (pow_eq_zero_of_le (show k ≤ k+n+1 by omega) hk)
  let i : Fin (k+n+1) := ⟨n,by omega⟩
  exact ⟨_,P.isRow hs i,fun _ h ↦ h.unique (P.isRow hs i)⟩

def row (t : Normal C) (hs : RowType C s 0) (n : ℕ) : ClassicalSpace (Mult t n) :=
  (equation_9_8 t hs n).choose

theorem row_spec (t : Normal C) (hs : RowType C s 0) (n : ℕ) :
    IsRow t s n (row t hs n) :=
  (equation_9_8 t hs n).choose_spec.1

theorem signature (t : Normal C) (hs : RowType C s 0) (n : ℕ) :
    (row t hs n).gradingSignature = t.e.pair n := by
  obtain ⟨k,hk⟩ := t.raising
  obtain ⟨P⟩ := model_exists hs (pow_eq_zero_of_le (show k ≤ k+n+1 by omega) hk)
  let i : Fin (k+n+1) := ⟨n,by omega⟩
  rw [(row_spec t hs n).unique (P.isRow hs i)]
  exact P.row_signature i

theorem signed_row (t : Normal C) (hs : RowType C s 0) (n : ℕ) :
    (row t hs n).gradingSignature = Moment.Signed.pair C t.X n :=
  (signature t hs n).trans (t.multiplicities hs n).symm

end St

end BMSZ.Cayley
