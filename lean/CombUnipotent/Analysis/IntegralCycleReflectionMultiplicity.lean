import CombUnipotent.Analysis.IntegralCycleReflectionSource
import CombUnipotent.MYD.SignatureSeparation
import CombUnipotent.MYD.GoodFibreLift

/-!
# Multiplicity one after the first lift at every test signature

Input diagrams have a fixed signature. Each absolute cut is recovered
from the signature after cutting, and the preceding signed diagram is
recovered from the tail by replacing the cut. The statement works for
all defects and uses no painted diagram on the intermediate group.
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult Theta
open scoped Classical

variable {v w : MarkedCycle} {s : Kind} {xs : DualPart} {p q : Signs}

theorem Apart.augment (h : Apart v w) (a b : ℤ × ℤ) :
    Apart (linearAugment a v) (linearAugment b w) := by
  intro x hx y hy he
  obtain ⟨⟨_,E,rfl⟩,hx₀,hx⟩ := map_support_source _ hx
  obtain ⟨⟨_,F,rfl⟩,hy₀,hy⟩ := map_support_source _ hy
  change x ∈ (linearAugment a (generator E)).support at hx
  change y ∈ (linearAugment b (generator F)).support at hy
  rw [Augment.linearAugment_generator] at hx hy
  obtain rfl : x = ILS.marked (a :: E) := by simpa [generator] using hx
  obtain rfl : y = ILS.marked (b :: F) := by simpa [generator] using hy
  rw [forgetPoint_eq,forgetPoint_eq] at he
  apply h _ hx₀ _ hy₀
  exact (forgetPoint_eq E).trans ((point_tail he).trans (forgetPoint_eq F).symm)

theorem Apart.typed_augment (h : Apart v w) (s : Kind) (a b : ℤ × ℤ) :
    Apart (Augment.marked s a v) (Augment.marked s b w) := by
  unfold Augment.marked
  split_ifs
  · exact h.augment _ _
  all_goals simp [Apart]

theorem MultiplicityFree.bd (hv : MultiplicityFree v) (γ : RootType) (a b : ℤ) (k : ℕ) :
    MultiplicityFree (Theta.bd γ a b k v) := by
  apply hv.map
  · intro X
    rw [bd_generator,bdTerm]
    exact (((MultiplicityFree.generator X).truncate _).character _).typed_augment _ _
  intro X Y h
  rw [bd_generator,bd_generator,bdTerm,bdTerm]
  apply Apart.typed_augment
  rw [truncate_generator,truncate_generator]
  split_ifs with hx hy
  · rw [T_generator,T_generator]
    apply apart_generator
    rw [unmark_T,unmark_T]
    exact fun he ↦ h (cut_recover hx hy he)
  all_goals simp [Apart]

theorem MultiplicityFree.cStar (hv : MultiplicityFree v) (p : Signs) (k : ℕ) :
    MultiplicityFree (Theta.cStar p k v) := by
  apply hv.map
  · intro X
    rw [Theta.cStar,cStarWith_generator,cStarTerm]
    exact ((MultiplicityFree.generator X).truncate _).typed_augment _ _
  intro X Y h
  rw [Theta.cStar,cStarWith_generator,cStarWith_generator,cStarTerm,cStarTerm]
  apply Apart.typed_augment
  rw [truncate_generator,truncate_generator]
  split_ifs with hx hy
  · exact apart_generator (fun he ↦ h (cut_recover hx hy he))
  all_goals simp [Apart]

theorem MultiplicityFree.dStar (hm : MultiplicityFree v) (hv : v ∈ fibreSpan s xs q)
    (ys : DualPart) (k : ℕ) : MultiplicityFree (Theta.dStar ys k v) := by
  rw [Theta.dStar,LinearMap.sum_apply]
  apply MultiplicityFree.sum
  · intro j _
    rw [dStarTerm,LinearMap.comp_apply]
    exact (hm.truncate _).typed_augment _ _
  intro i _ j _ hn
  rw [dStarTerm,dStarTerm,LinearMap.comp_apply,LinearMap.comp_apply]
  apply Apart.typed_augment
  apply cuts_apart hv
  intro he
  have h := congrArg Prod.fst he
  simp only [abs_int,dIndex] at h
  omega

theorem MultiplicityFree.ordinary (hm : MultiplicityFree v) (hv : v ∈ fibreSpan s xs q)
    (γ : RootType) (ys : DualPart) (p : Signs) :
    MultiplicityFree (ordinaryFormula γ ys q p v) := by
  rw [ordinaryFormula]
  split
  · exact hm.cm hv _ _ _ _
  exact hm.bd _ _ _ _

theorem MultiplicityFree.star (hm : MultiplicityFree v) (hv : v ∈ fibreSpan s xs q)
    (b : Kind) (ys : DualPart) (p : Signs) (δ : ℕ) :
    MultiplicityFree (starTheta b ys p δ v) := by
  rw [starTheta]
  split_ifs
  · exact hm.cStar _ _
  · exact hm.dStar hv _ _
  exact MultiplicityFree.zero

theorem MultiplicityFree.formula (hm : MultiplicityFree v) (hv : v ∈ fibreSpan s xs q)
    (b : Kind) (ys : DualPart) (p : Signs) :
    MultiplicityFree (MYD.formula b ys q p v) := by
  cases b with
  | B => exact hm.ordinary hv .Bplus _ _
  | C => exact hm.ordinary hv .C _ _
  | D => exact hm.ordinary hv .D _ _
  | M => exact hm.ordinary hv .M _ _
  | Cstar => exact hm.star hv .Cstar _ _ _
  | Dstar => exact hm.star hv .Dstar _ _ _

theorem rank_first_formula {τ : PBP} {wp : PPSet}
    (hs : Partition (orthogonal s) xs) (he : quaternionic s → xs.sum % 2 = 0)
    (hv : (τ.cycle wp).realize ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    {a : Signs × Bool} (ha : a ∈ SectionTen.tests s xs.sum) (i : SYD.Point) :
    forget (MYD.formula s xs q a.1 (SectionTen.source (τ.cycle wp).realize a.2)) i ≤ 1 := by
  have h := (MultiplicityFree.realize (τ.cycle_multiplicity wp)).source a.2
  exact (h.formula (SectionTen.test_data hs he hv ha).2.2 s xs a.1).weak_le_one i

end BMSZ.Orbit.MYD
