import CombUnipotent.AC.Upper
import CombUnipotent.Analysis.IntegralComparePower
import CombUnipotent.Analysis.IntegralCompareExact

/-! # Independence of the algebraic filtration in JAMS §8.1

The algebraic module is exhausted by either filtration. The comparison relation
and the opposite quotient from IntegralCompare use no topology. We check that
the complex compact group preserves the relation, then telescope the two
filtrations using additivity on the actual equivariant pieces.
-/

noncomputable section
namespace BMSZ.AC
open Module Orbit Analysis.SectionTen.Moment
open ClassicalSpace ClassicalSpace.PolarOrbit OrbitFibre.Polarized
open scoped Cayley.KS.Fibres

namespace Good
open Layers
open scoped Classical

variable {V X K : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {F G : Layers V X} {t : K → Module.End ℂ X}

private def seq (hF : AC.Good F t) (u : K) (z : F.sections) : F.sections :=
  ⟨fun n ↦ t u (z.val n),by
    obtain ⟨N,hN⟩ := z.prop.2
    exact ⟨fun n ↦ hF.stable u n _ (z.prop.1 n),N,fun n hn ↦ by simp [hN _ hn]⟩⟩

theorem related (hF : AC.Good F t) (hG : AC.Good G t) {k : ℤ} {x : F.Gr} {y : G.Gr}
    (h : F.Related G k x y) (u : K) :
    F.Related G k (hF.graded u x) (hG.graded u y) := by
  obtain ⟨z,w,rfl,rfl,h⟩ := h
  exact ⟨hF.seq u z,hG.seq u w,rfl,rfl,fun n ↦ congrArg (t u) (h n)⟩

variable (ha : F.act = G.act) (hF : AC.Good F t) (hG : AC.Good G t)

include hG in
theorem stable_shift (k : ℤ) : Stable hF.graded (F.compare G ha k) := by
  rintro u x ⟨y,h⟩
  exact ⟨_,hF.related hG h u⟩

theorem equiv_opposite (k : ℤ) (u : K) (x : F.compare G ha k) :
    Layers.opposite ha k ((stable_shift ha hF hG k).restrict u x) =
      ((stable_shift ha.symm hG hF (-k)).between
        (stable_shift ha.symm hG hF (-k-1))).modulo u (Layers.opposite ha k x) :=
  Layers.opposite_eq ha k _ ((stable_shift ha.symm hG hF (-k)).restrict u (partner ha k x))
    (hF.related hG (partner_related ha k x) u)

include hG in
theorem fits (z : F.sections) : ∃ k, Fits z G k := by
  obtain ⟨N,hN⟩ := z.prop.2
  have hb (m : ℕ) : ∃ k, ∀ n < m, z.val n ∈ G.space k := by
    induction m with
    | zero => exact ⟨0,fun _ h ↦ False.elim (by omega)⟩
    | succ n ih =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨j,hj⟩ := hG.exhaustive (z.val n)
      refine ⟨max i j,fun r hr ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h|rfl
      · exact G.mono (le_max_left _ _) (hi r h)
      · exact G.mono (le_max_right _ _) hj
  obtain ⟨k,hk⟩ := hb N
  refine ⟨(k:ℤ),fun n ↦ ?_⟩
  rcases le_or_gt n 0 with h|h
  · rw [readZ_zero _ h]
    exact Submodule.zero_mem _
  unfold readZ Layers.level
  rcases lt_or_ge n.toNat N with hn|hn
  · exact G.mono (by omega : k ≤ (n+k).toNat) (hk n.toNat hn)
  · rw [hN _ hn]
    exact Submodule.zero_mem _

include hF hG in
theorem full_shift : ∃ k, F.compare G ha k = ⊤ := by
  have := hF.fg
  have htop : ⨆ k, F.compare G ha k = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
    obtain ⟨k,hk⟩ := hG.fits z
    exact Submodule.mem_iSup_of_mem k ((mem_compare ha).mpr (related_some.mpr ⟨z,rfl,hk⟩))
  have hc : IsCompactElement (⊤ : Submodule (Poly V) F.Gr) :=
    (Submodule.fg_iff_compact _).mp Module.Finite.fg_top
  have hd : Directed (· ≤ ·) (F.compare G ha) := (compare_mono ha).directed_le
  have hs : DirectedOn (· ≤ ·) (Set.range (F.compare G ha)) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    obtain ⟨c,hc⟩ := hd a b
    exact ⟨_,⟨c,rfl⟩,hc⟩
  obtain ⟨_,⟨k,rfl⟩,hle⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp hc
    _ (Set.range_nonempty _) hs htop.ge
  exact ⟨k,top_unique hle⟩

include ha hF hG in
theorem transfer_power {I : Ideal (Poly V)} {n : ℕ} (hI : power F.Gr I n = ⊥) :
    ∃ m, power G.Gr I m = ⊥ := by
  obtain ⟨k,hk⟩ := full_shift ha.symm hG hF
  obtain ⟨l,hl⟩ := full_shift ha hF hG
  let m := (k+l+1).toNat
  have hm : k-(m:ℤ) ≤ -l-1 := by unfold m; omega
  exact ⟨n*m,bot_unique ((compare_repeat ha.symm hI hk m).trans
    ((compare_mono ha.symm hm).trans (compare_bottom hl).le))⟩

variable {B : Type*} [AddCommGroup B] [PartialOrder B] (C : Associated.{0} (Poly V) K B)

def portion (k : ℤ) : B := C.value (stable_shift ha hF hG k).restrict

def balance (k : ℤ) : B :=
  portion ha hF hG C k + portion ha.symm hG hF C (-k-1)

variable (vf : C.valid hF.graded) (vg : C.valid hG.graded)
include vf vg

theorem balance_step (k : ℤ) :
    balance ha hF hG C k = balance ha hF hG C (k-1) := by
  have e := (C.short (v := (stable_shift ha hF hG (k-1)).restrict)
    (w := (stable_shift ha hF hG k).restrict)
    (t := ((stable_shift ha.symm hG hF (-k)).between
      (stable_shift ha.symm hG hF (-k-1))).modulo)
    (Submodule.inclusion (compare_le ha k)) (Layers.opposite ha k)
    (Submodule.inclusion_injective _) (opposite_onto ha k) (opposite_exact ha k)
    (fun _ _ ↦ rfl) (equiv_opposite ha hF hG k)
    (Associated.of_inclusion vf _)).2.2
  have f := Associated.step vg (stable_shift ha.symm hG hF (-k))
    (stable_shift ha.symm hG hF (-k-1)) (compare_le ha.symm (-k))
  unfold balance portion
  rw [show -(k-1)-1 = -k by omega,e,f,add_assoc,add_comm _ (C.value
    (stable_shift ha.symm hG hF (-k-1)).restrict)]
  rfl

theorem balance_const (m n : ℤ) :
    balance ha hF hG C m = balance ha hF hG C n := by
  refine Int.inductionOn' (motive := fun j ↦ balance ha hF hG C m =
    balance ha hF hG C j) n m rfl ?_ ?_
  · intro j _ ih
    rw [balance_step ha hF hG C vf vg (j+1),add_sub_cancel_right]
    exact ih
  · intro j _ ih
    exact ih.trans (balance_step ha hF hG C vf vg j)

omit vf vg

theorem portion_zero (k : ℤ) (hk : F.compare G ha k = ⊥) :
    portion ha hF hG C k = 0 := by
  have : Subsingleton (F.compare G ha k) := by
    exact ⟨fun x y ↦ Subtype.ext ((show x.val = 0 from hk.le x.prop).trans
      (show y.val = 0 from hk.le y.prop).symm)⟩
  exact (C.zero (stable_shift ha hF hG k).restrict).2

theorem portion_full (vf : C.valid hF.graded) (k : ℤ) (hk : F.compare G ha k = ⊤) :
    portion ha hF hG C k = C.value hF.graded :=
  (Associated.full (stable_shift ha hF hG k) hk vf).symm

include ha in
theorem value_eq (vf : C.valid hF.graded) (vg : C.valid hG.graded) :
    C.value hF.graded = C.value hG.graded := by
  obtain ⟨m,hm⟩ := full_shift ha hF hG
  obtain ⟨n,hn⟩ := full_shift ha.symm hG hF
  have e := balance_const ha hF hG C vf vg m (-n-1)
  unfold balance at e
  rw [portion_full ha hF hG C vf _ hm,portion_zero ha.symm hG hF C _ (compare_bottom hm),
    add_zero,portion_zero ha hF hG C _ (compare_bottom hn),zero_add,
    show -(-n-1)-1 = n by omega,portion_full ha.symm hG hF C vg _ hn] at e
  exact e

end Good

variable {V K X : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Group K] [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V}
  {s : Cover K Q} {xs : DualPart}

theorem HC.valid (M : HC s X) (hs : Sheet s) (hk : Matched s M.K)
    {F : Layers V X} (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    (hp : ∃ m, power F.Gr (output Q xs) m = ⊥) : (classes s xs).valid hF.graded := by
  exact Cycle.valid_iff.mpr ⟨M.noetherian hF ha,hp,_,rfl,_,M.matched_algebraic hF ha hs hk⟩

/-- The equality is in the entire ordered stabilizer group for the specified
column list. The proof works for all lists, including those with no orbit. -/
def FilterIndependence (s : Cover K Q) (xs : DualPart) : Prop :=
  Sheet s → ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X),
    Matched s M.K → ∀ (F G : Layers V X) (hF : Good F M.K) (hG : Good G M.K),
    (∀ u, F.act u = M.D (HC.direction Q u)) →
    (∀ u, G.act u = M.D (HC.direction Q u)) →
    (∃ m, power F.Gr (output Q xs) m = ⊥) →
      (∃ n, power G.Gr (output Q xs) n = ⊥) ∧
      (classes s xs).valid hF.graded ∧ (classes s xs).valid hG.graded ∧
      (classes s xs).value hF.graded = (classes s xs).value hG.graded

theorem filter_independence (s : Cover K Q) (xs : DualPart) : FilterIndependence s xs := by
  rintro hs X _ _ M hk F G hF hG ha hb ⟨m,hp⟩
  have he : F.act = G.act := funext fun u ↦ (ha u).trans (hb u).symm
  have hq := Good.transfer_power he hF hG hp
  have vf := M.valid hs hk hF ha ⟨m,hp⟩
  have vg := M.valid hs hk hG hb hq
  exact ⟨hq,vf,vg,Good.value_eq he hF hG (classes s xs) vf vg⟩

end BMSZ.AC
