import CombUnipotent.AC.AllWords
import CombUnipotent.AC.DimensionGrowth
import CombUnipotent.AC.HilbertGrowth

/-! # Linear detection and the dimension inequality for the whole symbol support -/

noncomputable section
namespace BMSZ.AC.Growth
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open BMSZ.Theory.MixedBound Symbols Fock

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

variable [FiniteDimensional ℂ V]

theorem detect (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    {r : ℕ} {f : Fin r → matrixLie Q} (hs : ∀ i, f i ∈ short Q)
    (hf : Submodule.span ℂ (Set.range f) = ⊤)
    {b : ℕ} (hb : F.Generated b) : detects M F (r*4) b := by
  intro k u hu h
  refine annihilates hf hF ha hb ?_
  intro x hx
  have hm (l : List (Fin r)) (hl : l.length ≤ r * (4*k)) :
      M.fibre.d u (M.fibre.d (AV.word (letters f) l) x) = 0 := by
    apply h
    rw [mul_assoc,add_comm]
    exact F.mono (Nat.add_le_add_left hl b) (word_layer (f := f) hF ha hx l)
  have hw : ∀ l : List (Fin r), AV.iter (letters f) u l ∈ (atVector M x).ker :=
    reduce_length (lie_letters hf) u _ (4*k)
      (fun i ↦ filtered_bound (hs i) k u hu)
      (fun l hl ↦ AV.short_commutators hm l hl)
  exact allWords_iff.mpr (AV.kill_words (M := M.fibre) (v := x) (u := u)
    (f := letters f) (fun l ↦ LinearMap.mem_ker.mp (hw l)))

/-- Issue 196. The constants are four times the number of letters
and the first index at which the good filtration recurrence holds. -/
theorem detection (s : Cover G Q) : OperatorDetection s := by
  intro X _ _ M F hF ha
  obtain ⟨b,hb⟩ := hF.eventual
  obtain ⟨r,f,hs,hf⟩ := finite_generators Q
  exact ⟨r*4,b,detect hF ha hs hf (fun n hn ↦ (hb n hn).le)⟩

/-- Issue 191. No orbit, length or central character is prescribed. -/
theorem symbol_growth (s : Cover G Q) : SymbolGrowth s :=
  of_estimates (hilbert s) (detection s)

end BMSZ.AC.Growth
