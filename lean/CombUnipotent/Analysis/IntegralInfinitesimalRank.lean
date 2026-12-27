import CombUnipotent.Analysis.IntegralInfinitesimalJet
import CombUnipotent.Analysis.IntegralInfinitesimalJordan

/-! # Determinantal equations detect all infinitesimal changes of Jordan type -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T B : Module.End ℂ V}
  {xs : DualPart}

def point (T : Module.End ℂ V) : Coordinate V → ℂ := fun a ↦ a T

variable [FiniteDimensional ℂ V] {F : Poly V → ℂ}

theorem power_entry (h : Jet (point T) (point B) F) (n : ℕ) (v : V) (l : Module.Dual ℂ V) :
    ∃ p : Poly V, (∀ A, ev A p = l ((A^n) v)) ∧ F p = l (powerD T B n v) := by
  induction n generalizing l with
  | zero =>
    exact ⟨C (l v),fun A ↦ by rw [pow_zero]; exact eval_C _,by simp [powerD,h.const]⟩
  | succ n ih =>
    let b := Module.finBasis ℂ V
    let a (i) : Coordinate V := l.comp (LinearMap.applyₗ (b i))
    choose p hp hq using fun i ↦ ih (b.coord i)
    have hm (A : Module.End ℂ V) (w : V) :
        l (A w) = ∑ i, (b.coord i) w * a i A := by
      conv_lhs => rw [← b.sum_repr w]
      simp only [map_sum,map_smul,smul_eq_mul,a,Basis.coord_apply]
      rfl
    refine ⟨∑ i, p i * X (a i),fun A ↦ ?_,?_⟩
    · rw [map_sum,pow_succ',mul_apply_eq_comp,hm]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,hp]
      congr 1
      exact eval_X _
    rw [h.sum,powerD,LinearMap.add_apply,map_add,mul_apply_eq_comp,mul_apply_eq_comp,hm,hm T,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [h.mul,h.coord,hq,eval_X,show eval (point T) (p i) = _ from hp i T,mul_comm (point T _)]
    rfl

theorem entry_rank {κ : Type*} [Fintype κ] [DecidableEq κ]
    (s : κ → V) (a : κ → Module.Dual ℂ V) (A : Module.End ℂ V) (n : ℕ)
    (M : Matrix κ κ ℂ) (hM : ∀ i j, M i j = a i ((A^n) (s j)))
    (hlt : powerRank A n < Fintype.card κ) : M.det = 0 := by
  by_contra hn
  let f := (LinearMap.pi a).comp (range (A^n)).subtype
  let v : κ → range (A^n) := fun j ↦ (A^n).rangeRestrict (s j)
  have hm : M.col = f ∘ v := by
    funext i j
    exact hM j i
  have hi := Matrix.linearIndependent_cols_of_det_ne_zero hn
  rw [hm] at hi
  exact hlt.not_ge (LinearIndependent.of_comp f hi).fintype_card_le_finrank

theorem rank_test (h : Jet (point T) (point B) F) (n : ℕ) (v : V)
    (hv : (T^n) v = 0) (l : Module.Dual ℂ V) (hl : ∀ u ∈ range (T^n), l u = 0) :
    ∃ p : Poly V, (∀ A, powerRank A n ≤ powerRank T n → ev A p = 0) ∧
      F p = l (powerD T B n v) := by
  classical
  let U := range (T^n)
  let b := Module.finBasis ℂ U
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr U.subtype_injective)
  choose s hs using fun i ↦ (b i).property
  let κ := Option (Fin (finrank ℂ U))
  let c : κ → V := fun i ↦ i.elim v s
  let a : κ → Module.Dual ℂ V := fun i ↦ i.elim l (fun j ↦ (b.coord j).comp p)
  choose g hg hk using fun i j ↦ power_entry h n (c j) (a i)
  let M : Matrix κ κ (Poly V) := Matrix.of g
  refine ⟨M.det,?_,?_⟩
  · intro A hA
    rw [RingHom.map_det]
    apply entry_rank c a A n _ (fun i j ↦ hg i j A)
    rw [show Fintype.card κ = finrank ℂ U + 1 by simp [κ]]
    exact Nat.lt_succ_of_le hA
  rw [h.det M none]
  · exact hk none none
  · intro i
    change ev T (g i none) = 0
    rw [hg,show c none = v from rfl,hv,map_zero]
  intro i j hj
  change ev T (g i j) = _
  rw [hg]
  cases j with
  | none => contradiction
  | some j =>
    rw [show c (some j) = s j from rfl,hs]
    cases i with
    | none => exact hl _ (b j).property
    | some i =>
      change b.coord i (p (U.subtype (b j))) = _
      rw [← LinearMap.comp_apply p U.subtype,hp,LinearMap.id_apply,Basis.coord_apply,Basis.repr_self]
      by_cases he : j = i
      · subst j; simp
      rw [Finsupp.single_apply,ite_eq_right (Ne.symm he),ite_eq_right (show some i ≠ some j from fun h ↦ he (Option.some.inj h.symm))]

theorem tangent (h : Jet (point T) (point B) F) (ht : HasColumns T xs)
    (Z : Set (Module.End ℂ V)) (hz : ∀ p ∈ rankIdeal Z xs, F p = 0) : Tangent T B := by
  intro n v hv
  let U := range (T^n)
  apply (Submodule.Quotient.mk_eq_zero U).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  obtain ⟨p,hp,hf⟩ := rank_test h n v (mem_ker.mp hv) (l.comp U.mkQ)
    (fun u hu ↦ by rw [LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero U).mpr hu,map_zero])
  exact hf.symm.trans (hz p (fun A _ hA ↦ hp A ((hA n).trans_eq (ht n).symm)))

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal
