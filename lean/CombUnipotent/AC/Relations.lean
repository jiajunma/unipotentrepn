import CombUnipotent.AC.Summand

/-! # Additivity of the geometric summand on exact sequences -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {i : (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).points}
  {j : (orbitRanks P xs).points}

variable (hs : ClassicalCover s) (ht : ClassicalCover t) (c : Polarized P Q xs α β)

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
  [FiniteDimensional ℂ Z]
  {ρ : At s i →* Module.End ℂ X} {σ : At s i →* Module.End ℂ Y}
  {τ : At s i →* Module.End ℂ Z}

abbrev RegularAt (s : Cover G Q) {i : (orbitRanks Q ys).points}
    {X : Type} [AddCommGroup X] [Module ℂ X] (ρ : At s i →* Module.End ℂ X) :=
  Stabilizer.Polynomial (Stabilizer.groupAt s (orbitRanks Q ys)) (Stabilizer.coordinates s) ρ

include hs in
omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z] in
/-- The same partner intertwines both maps of the sequence on quotients. -/
theorem action_exact {f : W →ₗ[ℂ] V} (hf : f ∈ incident P Q i j)
    (m : PolynomialActions s t β a b) (hr : RegularAt s σ)
    (e : Seq (S := ℂ) (Stabilizer.operators ρ) (Stabilizer.operators σ)
      (Stabilizer.operators τ)) :
    let hp := partners s t c hf
    Nonempty (Seq (S := ℂ) (Stabilizer.operators (action ρ hp))
      (Stabilizer.operators (action σ hp)) (Stabilizer.operators (action τ hp))) := by
  obtain ⟨l,r,hl,hr',heq,hx,hy⟩ := Joint.exact hs m c hf ρ σ τ hr e
  let hp := partners s t c hf
  exact ⟨l,r,hl,hr',heq,action_map hp e.j (fun g x ↦ e.left g x) l hx,
    action_map hp e.q (fun g y ↦ e.right g y) r hy⟩

/-- Work on arbitrary spaces before specializing to the coordinate
representatives of the group presentation. -/
def piece (hr : RegularAt s ρ) (j : (orbitRanks P xs).points) : KGroup (dualCover t) xs :=
  if h : (incident P Q i j).Nonempty then
    Stabilizer.ofAction (action_regular hs ht h.choose_spec (partners s t c h.choose_spec) hr)
  else 0

theorem piece_add (m : PolynomialActions s t β a b)
    (hx : RegularAt s ρ) (hy : RegularAt s σ) (hz : RegularAt s τ)
    (e : Seq (S := ℂ) (Stabilizer.operators ρ) (Stabilizer.operators σ)
      (Stabilizer.operators τ)) (j : (orbitRanks P xs).points) :
    piece hs ht c hy j = piece hs ht c hx j + piece hs ht c hz j := by
  by_cases h : (incident P Q i j).Nonempty
  · simp only [piece,dite_eq_left h]
    exact Stabilizer.ofAction_add _ _ _ (action_exact hs c h.choose_spec m hy e).some
  simp only [piece,dite_eq_right h,add_zero]

variable (A B C : Generator s (DualPart.momentDescent xs (finrank ℂ V)))

theorem piece_is_summand (j : (orbitRanks P xs).points) :
    Summand A t j (piece hs ht c A.regular j) := by
  unfold piece
  split
  next h => exact value_summand hs ht c h.choose_spec
  next h => exact ⟨fun _ ↦ rfl,fun f hf ↦ (h ⟨f,hf⟩).elim⟩

theorem piece_nonneg (j : (orbitRanks P xs).points) :
    0 ≤ piece hs ht c A.regular j := by
  unfold piece
  split
  · exact Stabilizer.ofAction_nonneg _
  exact le_rfl

def total : KGroup (dualCover t) xs := ∑ j, piece hs ht c A.regular j

theorem total_add (m : PolynomialActions s t β a b) (h : Stabilizer.Exact A B C) :
    total hs ht c B = total hs ht c A + total hs ht c C := by
  obtain ⟨i,d,ρ,hx⟩ := A
  obtain ⟨j,e,σ,hy⟩ := B
  obtain ⟨k,l,τ,hz⟩ := C
  obtain ⟨u,v,⟨w⟩⟩ := h
  change i = j at u
  change k = j at v
  subst i k
  rw [total,total,total,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ ↦ piece_add hs ht c m hx hy hz w j)

end BMSZ.AC.Joint
