import CombUnipotent.Analysis.IntegralFockScalarBaire

/-! # A product identity with no unknown scalar function -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Canonical.Action
open Kernel Topology

variable {G : Type*} [Group G] [TopologicalSpace G] {l : ℕ}
  (A : Canonical.Action G l) {K : Subgroup G} (j : K) (χ : G → ℂ)

def readWord (p : K × G) : ℂ := χ p.1 / (A.phase (word j p) (j.val*p.2) : ℂ)

/-- The phase assigned to a product of two words is determined by the two factors. -/
def ProductTest : Prop :=
  ∀ p q r : K × G, word j r = word j p * word j q →
    A.readWord j χ r = A.readWord j χ p * A.readWord j χ q * A.phase (word j p) (word j q)

variable (hk : ∀ g ∈ K, (A.lift g).UnitaryFrame)

include hk in
theorem read_one (k : K) : A.readWord j χ (k,1) = χ k := by
  rw [readWord,word_one,mul_one,A.trivial_left (hk _ k.property),Circle.coe_one,div_one]

include hk in
theorem read_split (u : A.Split) (he : ∀ g ∈ K, (u.z g : ℂ) = χ g) (p : K × G) :
    A.readWord j χ p = (u.z (word j p) : ℂ) := by
  rw [A.split_word j hk u p,Circle.coe_div,he _ p.1.property,readWord]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SigmaCompactSpace G] [CompactSpace K]

omit [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G] [CompactSpace K] in
theorem word_cont : Continuous (word j) :=
  ((continuous_subtypeVal.comp continuous_fst).mul (continuous_snd.mul continuous_const)).mul
    (continuous_const.mul continuous_snd).inv

omit [T2Space G] [SigmaCompactSpace G] [CompactSpace K] in
theorem read_cont (hc : ContinuousOn χ (K : Set G)) : Continuous (A.readWord j χ) := by
  have h₀ : Continuous (fun p : K × G ↦ j.val*p.2) := continuous_const.mul continuous_snd
  have h₁ : Continuous (fun p : K × G ↦ (word j p,j.val*p.2)) :=
    (word_cont j).prodMk h₀
  have ht := A.phase_cont.comp h₁
  exact ((continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_fst).div
    (continuous_subtypeVal.comp ht) (fun _ ↦ Circle.coe_ne_zero _)

include hk in
theorem test_split (hs : Function.Surjective (word j))
    (hc : ContinuousOn χ (K : Set G)) (hχ : ∀ g ∈ K, ‖χ g‖ = 1)
    (ht : A.ProductTest j χ) : ∃ u : A.Split, ∀ g ∈ K, (u.z g : ℂ) = χ g := by
  have hn (p : K × G) : ‖A.readWord j χ p‖ = 1 := by
    rw [readWord,norm_div,hχ _ p.1.property,Circle.norm_coe,div_one]
  let b (p : K × G) : Circle := ⟨A.readWord j χ p,by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    simpa using hn p⟩
  let w : G → K × G := Function.surjInv hs
  have hw (g : G) : word j (w g) = g := Function.surjInv_eq hs g
  have he (p : K × G) : b (w (word j p)) = b p := by
    have e : word j (w (word j p)) = word j p * word j (1,1) := by
      rw [hw,word_one]; exact (mul_one _).symm
    have hi := ht p (1,1) _ e
    have hi' := ht p (1,1) p (by rw [word_one]; exact (mul_one _).symm)
    exact Circle.ext (hi.trans hi'.symm)
  have hm (g h : G) : b (w (g*h)) = b (w g) * b (w h) * A.phase g h := by
    apply Circle.ext
    rw [Circle.coe_mul,Circle.coe_mul]
    have hp := ht (w g) (w h) (w (g*h)) (by rw [hw,hw,hw])
    rw [hw,hw] at hp
    exact hp
  have hb : Continuous (fun p : K × G ↦ b (w (word j p))) := by
    simp only [he]
    exact continuous_induced_rng.mpr (A.read_cont j χ hc)
  have hcont := split_cont (word j) (word_cont j) hs (fun g ↦ b (w g)) hb
    A.phase A.phase_cont hm
  refine ⟨⟨_,hcont,hm⟩,?_⟩
  intro g hg
  have hg' := congrArg (fun z : Circle ↦ (z : ℂ)) (he (⟨g,hg⟩,1))
  rw [word_one] at hg'
  exact hg'.trans (A.read_one j χ hk ⟨g,hg⟩)

end BMSZ.Analysis.Heisenberg.Canonical.Action
