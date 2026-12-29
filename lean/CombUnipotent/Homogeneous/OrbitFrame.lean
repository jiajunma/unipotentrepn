import CombUnipotent.Homogeneous.OrbitCoordinates

/-! # Polynomial frames for gluing matrices specified on a group -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {A : CoordAlg K G} {D : CoordAlg K H} {U : Subgroup G} {W : Subgroup H}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D' : G → G → Matrix ι ι K}

/-- A polynomial extension on pairs, normalized and transitive whenever
the lifts lie in the same right coset. -/
structure CosetCocycle (U : Subgroup G) (B : CoordAlg K G)
    (T : G → G → Matrix ι ι K) : Prop where
  poly : ∀ i j, (fun p : G × G ↦ T p.1 p.2 i j) ∈ productRing B B
  one : ∀ g, T g g = 1
  mul : ∀ x y z, x⁻¹ * y ∈ U → y⁻¹ * z ∈ U → T x y * T y z = T x z

omit [Group G] [Fintype ι] [DecidableEq ι] in
theorem lift_entries (h : ∀ i j, (fun p : G × G ↦ D' p.1 p.2 i j) ∈ productRing B B) :
    ∃ T : Matrix ι ι (B ⊗[K] B), ∀ x y, evaluated T (evalAt B x) (evalAt B y) = D' x y := by
  choose t ht using (fun i j ↦ (product_mem B B _).mp (h i j))
  exact ⟨Matrix.of t,fun x y ↦ Matrix.ext fun i j ↦ ht i j x y⟩

theorem OrbitAlgebra.cocycle (q : OrbitAlgebra U A B) (h : CosetCocycle U B D') :
    ∃ T : Matrix ι ι (B ⊗[K] B), PointCocycle (Subalgebra.inclusion q.sub) T K ∧
      ∀ x y, evaluated T (evalAt B x) (evalAt B y) = D' x y := by
  obtain ⟨T,he⟩ := lift_entries h.poly
  refine ⟨T,⟨?_,?_⟩,he⟩
  · intro x
    obtain ⟨g,rfl⟩ := q.group.points x
    rw [he,h.one]
  intro x y z hxy hyz
  obtain ⟨a,rfl⟩ := q.group.points x
  obtain ⟨b,rfl⟩ := q.group.points y
  obtain ⟨c,rfl⟩ := q.group.points z
  rw [he,he,he]
  exact h.mul _ _ _ ((q.fibres a b).mp (AlgHom.ext hxy)) ((q.fibres b c).mp (AlgHom.ext hyz))

variable [IsAlgClosed K] [CharZero K]

theorem OrbitAlgebra.frame (q : OrbitAlgebra U A B) (h : CosetCocycle U B D')
    (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A) :
    ∃ a ∉ p.asIdeal, ∃ M : Matrix ι ι B,
      (∀ x y, x⁻¹ * y ∈ U → D' x y * M.map (evalAt B y) = M.map (evalAt B x)) ∧
      (∀ x, a.val x ≠ 0 → M.det.val x ≠ 0) ∧ ∃ x, a.val x ≠ 0 := by
  have := q.group.finite
  obtain ⟨T,ht,he⟩ := q.cocycle h
  obtain ⟨a,ha,M,hm,hd,x,hx⟩ := open_frame _ T p hp (Subalgebra.inclusion_injective q.sub) ht
  obtain ⟨g,rfl⟩ := q.group.points x
  refine ⟨a,ha,M,?_,fun x ↦ hd (evalAt B x),g,hx⟩
  intro x y hxy
  rw [← he]
  exact hm _ _ (fun c ↦ DFunLike.congr_fun ((q.fibres x y).mpr hxy) c)

end BMSZ.Homogeneous
