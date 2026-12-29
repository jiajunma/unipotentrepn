import CombUnipotent.AC.SymbolPieces

/-! # Uniformly bounded degree in the graded module produced by one good filtration -/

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

open MvPolynomial AV.NormalImages

variable {r q : ℕ} (l : Fin r → Coordinate V) (w : Fin q → F.Gr)

variable [FiniteDimensional ℂ V]

theorem generates (b : Basis (Fin r) ℂ Q.p)
    (hl : ∀ i, (l i).comp Q.p.subtype = b.coord i)
    (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    {N : ℕ} (hn : F.Generated N)
    (hw : truncation F N ≤ Submodule.span ℂ (Set.range w)) (n : ℕ) :
    truncation F n ≤ generated l w n := by
  have init {i : ℕ} (hi : i ≤ N) (x : F.space i) :
      F.term i x ∈ generated l w i := by
    have h : Submodule.span ℂ (Set.range w) ≤ generated l w i :=
      Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact generators_mem l w i j)
    exact h (hw (Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem hi (LinearMap.mem_range_self _ _))))
  have terms (i : ℕ) (x : F.space i) : F.term i x ∈ generated l w i := by
    induction i with
    | zero => exact init (Nat.zero_le _) x
    | succ i ih =>
      by_cases hi : i+1 ≤ N
      · exact init hi x
      let S := generated l w (i+1)
      let U := (S.comap (F.term (i+1))).map (F.space (i+1)).subtype
      have hu : F.space (i+1) ≤ U := by
        refine le_trans (hn i (by omega)) (sup_le ?_ (Submodule.span_le.mpr ?_))
        · intro y hy
          refine ⟨⟨y,F.mono (Nat.le_succ i) hy⟩,?_,rfl⟩
          change F.term (i+1) _ ∈ S
          rw [F.term_zero _ _ hy]
          exact S.zero_mem
        rintro _ ⟨u,y,hy,rfl⟩
        refine ⟨⟨_,F.step u i y hy⟩,?_,rfl⟩
        change F.term (i+1) ⟨_,F.step u i y hy⟩ ∈ S
        rw [F.term_act i ⟨y,hy⟩ u]
        exact raises l w b hl ha u (ih _)
      obtain ⟨z,hz,he⟩ := hu x.prop
      obtain rfl : z = x := Subtype.ext he
      exact hz
  refine iSup_le fun i ↦ iSup_le fun hi ↦ ?_
  rintro _ ⟨x,rfl⟩
  exact generated_mono l w hi (terms i x)

omit [FiniteDimensional ℂ V] in
theorem coded {d : ℕ} (h : Restricted (equations F l) d) :
    ∃ C : ℕ, ∀ n (S : Submodule ℂ F.Gr), S ≤ generated l w n →
      finrank ℂ S ≤ C * (n+1)^d := by
  obtain ⟨N,hn⟩ := threshold _ h
  refine ⟨q * Fintype.card (Labels r d N),fun n S hs ↦ ?_⟩
  let f : Fin q × Code r d N n → F.Gr := fun t ↦ value (applyTo l (w t.1)) t.2
  have hj (j : Fin q) (p) (hp : p ∈ equations F l) :
      applyTo l (w j) p = 0 :=
    Module.mem_annihilator.mp (show rename l p ∈ Module.annihilator (Poly V) F.Gr from hp) _
  have ht : generated l w n ≤ Submodule.span ℂ (Set.range f) := by
    refine iSup_le fun j ↦ le_trans
      (AV.NormalImages.generated _ (applyTo l (w j)) (hj j) hn n) (Submodule.span_mono ?_)
    rintro _ ⟨x,rfl⟩
    exact ⟨(j,x),rfl⟩
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range f)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range f)
  apply (Submodule.finrank_mono (hs.trans ht)).trans
  apply (finrank_span_le_card (Set.range f)).trans
  rw [Set.toFinset_card]
  apply (Fintype.card_range_le f).trans
  simp only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,mul_assoc,le_refl]

end BMSZ.AC.Growth
