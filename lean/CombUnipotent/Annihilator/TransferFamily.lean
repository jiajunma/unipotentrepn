import CombUnipotent.Annihilator.Programs
import CombUnipotent.Annihilator.Average
import CombUnipotent.Annihilator.VermaFamily
import CombUnipotent.Annihilator.Dominance

/-!
# Surjectivity by transfer from a dominant Verma

Only the reference vector is required to be dominant. One common
auxiliary shift works for any prescribed value, including on a wall.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I J : Type} {M : I → Fibre D.U} {N : J → Fibre D.U}

theorem Products.project_mem (M : I → Fibre D.U) (χ : BMSZ.Theory.TypeAPacket.Character D.U)
    (x : KGroup I) : project M χ x ∈ block M χ := by
  suffices (⊤ : Submodule ℂ (KGroup I)) ≤ (block M χ).comap (project M χ) from
    this Submodule.mem_top
  rw [← (irrBasis I).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change project M χ (irrBasis I i) ∈ block M χ
  rw [project_apply]
  split
  · exact basic _ ‹_›
  · exact Submodule.zero_mem _

theorem paired_sum {V W L : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (G : Submodule ℂ (V × W)) (f : L → V) (g : L → W) (s : Multiset L)
    (h : ∀ i, (f i,g i) ∈ G) : ((s.map f).sum,(s.map g).sum) ∈ G := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.map_zero,Multiset.map_zero,Multiset.sum_zero,Multiset.sum_zero]; exact G.zero_mem
  | cons i s ih => simpa using G.add_mem (h i) ih

namespace Programs
variable (P : Products T M) (U : Products T N) (c : Central R) (lam : B.Weight)
  {v : KGroup I} {x : KGroup J}
  (test : FaithfulAt (P.ops c) (U.ops c) v x)

include test in
theorem paired (Ψ : Coh (P.system c.χ lam)) (y : Q.Q → KGroup J)
    (hy : ∀ q, (Ψ.val q,y q) ∈ graph (P.ops c) (U.ops c) v x) :
    IsCoherent (U.system c.χ lam) y := by
  let G := graph (P.ops c) (U.ops c) v x
  constructor
  · intro q
    have he := step (P.ops c) (U.ops c) (.inr (lam + q.val)) (hy q)
    change (Products.project M _ (Ψ.val q),Products.project N _ (y q)) ∈ G at he
    rw [Products.project_keep M _ _ (Ψ.prop.1 q)] at he
    rw [← test.unique he (hy q)]
    exact Products.project_mem _ _ _
  intro f q
  change T.F at f
  have he := step (P.ops c) (U.ops c) (.inl f) (hy q)
  change ((P.system c.χ lam).tensor f (Ψ.val q),U.tensor f (y q)) ∈ G at he
  rw [Ψ.prop.2 f q] at he
  exact test.unique he (paired_sum G (fun β ↦ Ψ.val (q+β)) (fun β ↦ y (q+β))
    (T.weights f) fun β ↦ hy _)

include test in
theorem transfer (hg : RootGeometry R) (ho : CentreOrbits R)
    (ht : InvariantCharacters T) (ha : OrbitCharacters T)
    (live : ∀ i, Nontrivial (M i).V) (μ : Q.Q) (Ψ : Coh (P.system c.χ lam))
    (hv : Ψ.val μ = v) : ∃ Φ : Coh (U.system c.χ lam), Φ.val μ = x := by
  have := hg.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  let : Fintype (Q.stabilizer lam) := Fintype.ofFinite _
  let G := graph (P.ops c) (U.ops c) v x
  let V := G.map (LinearMap.fst ℂ (KGroup I) (KGroup J))
  have iffV (z : KGroup I) : z ∈ V ↔ ∃ y, (z,y) ∈ G := by
    constructor
    · rintro ⟨⟨a,b⟩,h,rfl⟩
      exact ⟨b,h⟩
    · rintro ⟨y,hy⟩
      exact ⟨(z,y),hy,rfl⟩
  have stable (i : T.F ⊕ B.Weight) (z : KGroup I) (hz : z ∈ V) : P.ops c i z ∈ V := by
    obtain ⟨y,hy⟩ := (iffV _).mp hz
    exact (iffV _).mpr ⟨_,step _ _ i hy⟩
  obtain ⟨q,hr,_⟩ := Q.regular lam hg
  let A := P.shifts c lam (P.invariant c lam ho ht) hg ho ha live
  have hstart : Ψ.val μ ∈ V := by
    rw [hv]
    exact (iffV _).mpr ⟨x,start _ _ _ _⟩
  obtain ⟨ψ,hψ,hvis⟩ := A.average V (fun f ↦ stable (.inl f))
    (fun p ↦ stable (.inr (lam + p.val))) (Q.free lam hg hr) μ Ψ hstart
  have hev : ψ.val μ = v := (show ψ.val μ = Ψ.val μ from hψ).trans hv
  choose y hy using fun p ↦ (iffV (ψ.val p)).mp ((mem_families _ _).mp hvis p)
  refine ⟨⟨y,paired P U c lam test ψ y hy⟩,?_⟩
  exact test.unique (show (v,y μ) ∈ G from hev ▸ hy μ) (start _ _ _ _)

end Programs

end BMSZ.Counting.Continuation.AV
