import CombUnipotent.Analysis.StarExactExchange

/-!
# Finite decompositions of the star operation and Hausdorff coinvariants
-/

noncomputable section
namespace BMSZ.Analysis.StarExact

open MeasureTheory Topology
variable {ι : Type*} {E F G : Type*} {U V : ι → Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F]
  [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  [∀ i, TopologicalSpace (U i)] [∀ i, IsTopologicalAddGroup (U i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- An open quotient by a coordinatewise kernel. -/
theorem quotient_split (e : E ≃L[ℂ] (∀ i, U i)) (K : Submodule ℂ E)
    (L : ∀ i, Submodule ℂ (U i)) (hk : ∀ x, x ∈ K ↔ ∀ i, e x i ∈ L i) :
    ∃ d : (E ⧸ K) ≃L[ℂ] (∀ i, U i ⧸ L i),
      ∀ x i, d (K.mkQ x) i = (L i).mkQ (e x i) := by
  let f := (ContinuousLinearMap.piMap fun i ↦ (L i).mkQL).comp e.toContinuousLinearMap
  have hq : IsOpenQuotientMap f :=
    (IsOpenQuotientMap.piMap (fun i ↦ (L i).isOpenQuotientMap_mkQ)).comp
      e.toHomeomorph.isOpenQuotientMap
  have h : K = f.toLinearMap.ker := by
    ext x
    rw [hk,LinearMap.mem_ker,funext_iff]
    exact forall_congr' fun i ↦ (Submodule.Quotient.mk_eq_zero _).symm
  obtain ⟨d,hd⟩ := OpenCell.quotient_exact (L := f) h hq.surjective hq.isOpenMap
  exact ⟨d,fun x i ↦ congrFun (hd x) i⟩

variable [Fintype ι]

/-- Orthogonal finite sums commute with taking the integral quotient.
Surjectivity on the dual side lets us test a single summand. -/
theorem star_split (e : E ≃L[ℂ] (∀ i, U i)) (r : F → (∀ i, V i))
    (hr : Function.Surjective r) (A : Pairing E F) (B : ∀ i, Pairing (U i) (V i))
    (ha : ∀ x y, A x y = ∑ i, B i (e x i) (r y i)) :
    ∃ d : Star A ≃L[ℂ] (∀ i, Star (B i)),
      ∀ x i, d (A.ker.mkQ x) i = (B i).ker.mkQ (e x i) := by
  classical
  apply quotient_split e _ _
  intro x
  constructor
  · intro h i
    apply (mem_radical (B i) _).mpr
    intro v
    obtain ⟨y,hy⟩ := hr (Pi.single i v)
    have hh := (mem_radical A x).mp h y
    rw [ha,hy,Finset.sum_eq_single i] at hh
    · simpa using hh
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji,map_zero]
    · simp
  · intro h
    apply (mem_radical A _).mpr
    intro y
    rw [ha]
    exact Finset.sum_eq_zero fun i _ ↦ (mem_radical (B i) _).mp (h i) _

/-- Applied to the Haar integrands, no compatibility of the integral
quotients themselves has to be postulated. -/
theorem integral_split [MeasurableSpace G] {dg : Measure G}
    (e : E ≃L[ℂ] (∀ i, U i)) (r : F → (∀ i, V i)) (hr : Function.Surjective r)
    (A : G → Pairing E F) (B : ∀ i, G → Pairing (U i) (V i))
    (ha : ∀ x y, Integrable (fun g ↦ A g x y) dg)
    (hb : ∀ i x y, Integrable (fun g ↦ B i g x y) dg)
    (he : ∀ g x y, A g x y = ∑ i, B i g (e x i) (r y i)) :
    let P := integratePair A ha
    let Q := fun i ↦ integratePair (B i) (hb i)
    ∃ d : Star P ≃L[ℂ] (∀ i, Star (Q i)),
      ∀ x i, d (P.ker.mkQ x) i = (Q i).ker.mkQ (e x i) := by
  apply star_split e r hr (integratePair A ha) (fun i ↦ integratePair (B i) (hb i))
  intro x y
  simp only [integratePair_apply,he]
  exact integral_finsetSum _ (fun i _ ↦ hb i _ _)

end BMSZ.Analysis.StarExact
