import CombUnipotent.Cayley.Isotypic

/-! # Evaluating intertwiners on the Cayley highest line, with its precise phase -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ} {l : ℕ} {t : Normal C}
open Moment.Strings

def tip (n : ℕ) : Std n := Block.crest n 1

def endpoint (t : Normal C) (n : ℕ) : Mult t n →ₗ[ℂ] V := value t (tip n)

theorem tip_eval (x : V) : pure n x (tip n) = Block.crest n x := by
  funext i
  rw [pure_apply,tip,Block.coords,Block.coords,smul_eq_mul,mul_one]

theorem Model.endpoint_apply (P : Model t l) (i : Fin l) (x : (P.A.M i).V) :
    endpoint t i.val (P.identify i x) = P.e (Blocks.embed P.A i x) := by
  change (P.identify i x).val (tip i.val) = _
  rw [P.evaluate,tip_eval]
  rfl

theorem Model.raised_X (P : Model t l) (x : P.A.module) :
    t.X (P.e x) = P.e ((Blocks.triple P.A).X x) := by
  simpa only [Normal.map_X] using! P.intertwines Sl.X x

theorem Model.level_iff (P : Model t l) (n : ℕ) (x : P.A.module) :
    P.e x ∈ level t.X n ↔ x ∈ level (Blocks.triple P.A).X n := by
  constructor
  · rintro ⟨he,y,hy⟩
    obtain ⟨z,rfl⟩ := P.e.surjective y
    change t.X (P.e x) = 0 at he
    rw [P.raised_X,← P.e.map_zero] at he
    refine ⟨P.e.injective he,z,P.e.injective ?_⟩
    exact (HalfFlag.intertwine_pow (f := P.e.toLinearMap) P.raised_X n z).symm.trans hy
  · rintro ⟨he,y,hy⟩
    refine ⟨?_,P.e y,?_⟩
    · change t.X (P.e x) = 0
      rw [P.raised_X,show (Blocks.triple P.A).X x = 0 from he,map_zero]
    exact (HalfFlag.intertwine_pow (f := P.e.toLinearMap) P.raised_X n y).trans (congrArg P.e hy)

variable [FiniteDimensional ℂ V] {s : Analysis.Kind} (hs : RowType C s 0)

theorem endpoint_peak (t : Normal C) (n : ℕ) :
    Peak C (row t hs n) t.X n (endpoint t n) := by
  obtain ⟨k,hk⟩ := t.raising
  obtain ⟨P⟩ := model_exists hs (pow_eq_zero_of_le (show k ≤ k+n+1 by omega) hk)
  let i : Fin (k+n+1) := ⟨n,by omega⟩
  rw [(row_spec t hs n).unique (P.isRow hs i)]
  change Peak C (P.rowSpace i) t.X i.val (endpoint t i.val)
  apply Peak.of_L
  · intro f
    obtain ⟨x,rfl⟩ := (P.identify i).surjective f
    rw [P.endpoint_apply,P.level_iff]
    exact Blocks.level P.A i x
  · intro f h
    obtain ⟨x,rfl⟩ := (P.identify i).surjective f
    rw [P.endpoint_apply,P.level_iff] at h
    rw [Blocks.independent _ _ _ h,map_zero]
  · exact (P.A.dot i).symm
  intro f
  change C.L (f.val (tip i.val)) = _
  rw [P.cartan,tip]
  have ht : (space i.val).L (Block.crest i.val 1) =
      phase ((-1:ℂ)^i.val) • Block.crest i.val 1 := Block.phase_crest unitLine 1
  rw [ht,map_smul]
  rfl

end St

end BMSZ.Cayley
