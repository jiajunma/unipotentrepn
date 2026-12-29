import CombUnipotent.Analysis.NativeSmoothChains

/-!
# Finite scalar tests for a smooth representation

Take the kernel of all translates of a finite family of scalar
functionals. The descending chain condition gives a minimal such
kernel. Separation by the continuous dual forces it to vanish.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis.SectionTen.Moment
variable {G : Type} [Group G] (X : Action G) {n : ℕ}
  (L : Fin n → X.V →L[ℂ] ℂ)

def samples : X.V →ₗ[ℂ] (Fin n → G → ℂ) where
  toFun x i g := L i (X.act g x)
  map_add' x y := by ext i g; simp
  map_smul' c x := by ext i g; simp

theorem samples_continuous : Continuous (samples X L) :=
  continuous_pi fun i ↦ continuous_pi fun g ↦ (L i).continuous.comp (X.cont g)

theorem samples_act (g : G) (x : X.V) (i : Fin n) (k : G) :
    samples X L (X.act g x) i k = samples X L x i (k*g) := by
  change L i (X.act k (X.act g x)) = L i (X.act (k*g) x)
  rw [map_mul]
  rfl

def silent : Invariant (operators X) :=
  ⟨(samples X L).ker, isClosed_eq (samples_continuous X L) continuous_const, by
    intro g x hx
    change samples X L (X.act g x) = 0
    change samples X L x = 0 at hx
    ext i k
    rw [samples_act,hx]
    rfl⟩

theorem silent_cons (f : X.V →L[ℂ] ℂ) :
    silent X (Fin.cons f L) ≤ silent X L := by
  intro x hx
  change samples X (Fin.cons f L) x = 0 at hx
  change samples X L x = 0
  funext i g
  simpa only [samples,LinearMap.coe_mk,AddHom.coe_mk,Fin.cons_succ,Pi.zero_apply] using
    congrFun (congrFun hx i.succ) g

theorem tests_of_dcc [PolynormableSpace ℂ X.V]
    (h : WellFounded ((· < ·) : Invariant (operators X) → _ → Prop)) :
    ∃ n, ∃ L : Fin n → X.V →L[ℂ] ℂ, Function.Injective (samples X L) := by
  let K : Set (Invariant (operators X)) := {M | ∃ n L, M = silent X (n := n) L}
  obtain ⟨_,⟨n,L,rfl⟩,hm⟩ := h.has_min K ⟨_,0,Fin.elim0,rfl⟩
  refine ⟨n,L,LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr (fun x hx ↦ ?_))⟩
  change x = 0
  by_contra hn
  have := separating (X := X.V)
  obtain ⟨f,hf⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hn
  have he := (silent_cons X L f).eq_or_lt.resolve_right (hm _ ⟨_,_,rfl⟩)
  have hh : x ∈ (silent X (Fin.cons f L)).val := he.symm ▸
    (show x ∈ (silent X L).val from hx)
  change samples X (Fin.cons f L) x = 0 at hh
  apply hf
  simpa [samples] using congrFun (congrFun hh 0) 1

theorem finite_tests {S : ClassicalGroup} {d : S.CoverData}
    {Y : Action S.G} (a : CasselmanWallach d (operators Y)) :
    ∃ n, ∃ L : Fin n → Y.V →L[ℂ] ℂ, Function.Injective (samples Y L) := by
  have := a.poly
  exact tests_of_dcc Y a.chains.2

end BMSZ.Howe.SmoothTower
