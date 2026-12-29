import CombUnipotent.Annihilator.Onto
import CombUnipotent.Annihilator.MatchWall
import CombUnipotent.Annihilator.PairAnn

/-! # Counting 4.6 and 4.7 for Harish-Chandra pairs -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
    {I J : Type} {Y : HighestLabels B I} {A : SmoothGroup} {F : RealFormData A D}
    {S : RealSetting F} {X : RealLabels S J}

namespace RealProducts
variable (U : RealProducts T X) (c : Central R) (lam : B.Weight)
    (Z : Standards R Y) (P : Products T Y.obj)
    [H : BMSZ.LocalAssumptions.RootAndCentre R]
    [C : BMSZ.LocalAssumptions.FiniteCharacters T]
    [V : BMSZ.LocalAssumptions.HighestCharacters Z]
    [B₀ : BMSZ.LocalAssumptions.FunctorTest Z P U c]
    [N : BMSZ.LocalAssumptions.VermaNumbers Z]
    [Top : BMSZ.LocalAssumptions.VermaTop Z]
    [BG : BMSZ.LocalAssumptions.ProjectiveReal Z P U c]
    [W : BMSZ.LocalAssumptions.WallNumbers Z Q] [D₀ : BMSZ.LocalAssumptions.Duflo Z]
    [Tw : BMSZ.LocalAssumptions.Twisting Z] [Rm : BMSZ.LocalAssumptions.RootImages R]
    (q : Q.Q) (hr : R.RegularWeight (lam+q.val)) (hd : R.DominantWeight (lam+q.val))
    [HV : BMSZ.LocalAssumptions.VermaFiltration Z T]
    [E : BMSZ.LocalAssumptions.VermaEndomorphisms Z]
    [K : BMSZ.LocalAssumptions.VermaKernel Z c]
    [A₀ : BMSZ.LocalAssumptions.ExtremalWeights T c]

include W Top BG HV E K A₀ in
/-- A dichotomy with the actual pair label and its annihilator. -/
theorem wall_cases (i : labels X c lam q) (p : Q.Q)
    (hp : R.DominantWeight (lam+p.val)) :
    let u := matchIndex c lam Z P q hr hd i
    let x := (U.regularBasis c lam Z P q hr i).val p
    (¬ Disjoint (R.descents lam u) (Q.wall lam p : Set _)) ∧ x = 0 ∨
      Disjoint (R.descents lam u) (Q.wall lam p : Set _) ∧
      ∃ j : labels X c lam p, x = irrBasis J j.val ∧
        (X.obj j.val).M.ann = Z.ideal (lam+p.val) u := by
  have hx := U.basis_value c lam Z P q hr i
  have ha := match_ideal c lam Z P q hr hd i
  rcases U.simple_or_zero c lam Z hr hd hp i _ hx with e | ⟨j,hj⟩
  · exact Or.inl ⟨U.zero_not_live c lam Z P hr hd hp _ i hx e _ ha,e⟩
  obtain ⟨h₁,h₂⟩ := U.match_wall c lam Z P hr hd hp _ i j hx hj _ ha
  exact Or.inr ⟨h₁,j,hj,h₂⟩

include W Top BG HV E K A₀ in
theorem lemma_4_7 (i : labels X c lam q) (p : Q.Q)
    (hp : R.DominantWeight (lam+p.val)) :
    let u := matchIndex c lam Z P q hr hd i
    let x := (U.regularBasis c lam Z P q hr i).val p
    (Disjoint (R.descents lam u) (Q.wall lam p : Set _) →
      ∃! j : labels X c lam p, x = irrBasis J j.val) ∧
    (x = 0 ↔ ¬ Disjoint (R.descents lam u) (Q.wall lam p : Set _)) := by
  rcases U.wall_cases c lam Z P q hr hd i p hp with ⟨h,e⟩ | ⟨h,j,e,_⟩
  · exact ⟨fun hd ↦ (h hd).elim,fun _ ↦ h,fun _ ↦ e⟩
  exact ⟨fun _ ↦ ⟨j,e,fun k hk ↦ Subtype.ext ((irrBasis J).injective (hk.symm.trans e))⟩,
    fun hz ↦ ((irrBasis J).ne_zero _ (e.symm.trans hz)).elim,fun hn ↦ (hn h).elim⟩

include W Top BG HV E K A₀ in
theorem match_ann (i : labels X c lam q) (p : Q.Q)
    (hp : R.DominantWeight (lam+p.val)) (v : R.weyl)
    (hv : v ∈ matchedCell c lam Z P q hr hd i) :
    PairAnn (fun j ↦ (X.obj j).M) ((U.regularBasis c lam Z P q hr i).val p)
      (Z.wallIdeal lam p v) := by
  rw [← Z.wall_ann P c lam p hp (matchIndex c lam Z P q hr hd i) v hv]
  rcases U.wall_cases c lam Z P q hr hd i p hp with ⟨h,e⟩ | ⟨h,j,e,hj⟩
  · rw [e,PairAnn.zero,Standards.wallIdeal,ite_eq_right h]
  rw [e,PairAnn.simple,Standards.wallIdeal,ite_eq_left h]
  exact hj

omit HV E K A₀ in
include BG W Top in
/-- Equality in the regular fibre is enough to identify the left cell.
Restrict the simultaneous splitting to its highest weight half. -/
theorem match_unique (i : labels X c lam q) (v : R.weyl)
    (he : (X.obj i.val).M.ann = Z.ideal (lam+q.val) v) :
    Z.leftCell P c lam v = matchedCell c lam Z P q hr hd i := by
  letI : BMSZ.LocalAssumptions.ProjectiveHigh Z P c := ⟨by
    intro l q p s hs hd hp hd'
    obtain ⟨u,h,_⟩ := BG.simultaneous l q p s hs hd hp hd'
    exact ⟨u,h⟩⟩
  apply Z.left_eq P c lam
  exact (Z.regular_cell P c lam q hr hd _ _).mp
    (he.symm.trans (match_ideal c lam Z P q hr hd i))

include W Top BG HV E K A₀ hd in
/-- Counting 4.6, including every singular dominant specialization. -/
theorem lemma_4_6 (i : labels X c lam q) :
    ∃! L : Set R.weyl, (∃ v, L = Z.leftCell P c lam v) ∧
      ∀ p : Q.Q, R.DominantWeight (lam+p.val) → ∀ v ∈ L,
        PairAnn (fun j ↦ (X.obj j).M) ((U.regularBasis c lam Z P q hr i).val p)
          (Z.wallIdeal lam p v) := by
  refine ⟨matchedCell c lam Z P q hr hd i,
    ⟨⟨_,rfl⟩,U.match_ann c lam Z P q hr hd i⟩,?_⟩
  rintro _ ⟨⟨v,rfl⟩,hs⟩
  have he := hs q hd v ⟨.refl,.refl⟩
  rw [U.basis_value,PairAnn.simple,Standards.wallIdeal,ite_eq_left (Z.live_regular lam q hr hd v)] at he
  exact U.match_unique c lam Z P q hr hd i v he

end RealProducts
end BMSZ.Counting.Continuation.AV
