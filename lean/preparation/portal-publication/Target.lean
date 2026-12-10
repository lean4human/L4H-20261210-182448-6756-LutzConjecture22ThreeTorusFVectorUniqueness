import Mathlib

open scoped BigOperators

/-- A finite abstract simplicial complex on the vertex set `Fin 15`. -/
structure LutzConjecture22Complex where
  faces : Finset (Finset (Fin 15))
  singleton_mem : ∀ v : Fin 15, {v} ∈ faces
  downward_closed : ∀ {s t : Finset (Fin 15)}, s ∈ faces → t ⊆ s → t ∈ faces

/-- Count the faces of dimension `d`. -/
def lutzConjecture22FaceCount (K : LutzConjecture22Complex) (d : ℕ) : ℕ :=
  (K.faces.filter (fun s => s.card = d + 1)).card

/-- The full f-vector ends at dimension three. -/
def LutzConjecture22HasSpecifiedFVector (K : LutzConjecture22Complex) : Prop :=
  lutzConjecture22FaceCount K 0 = 15 ∧
  lutzConjecture22FaceCount K 1 = 105 ∧
  lutzConjecture22FaceCount K 2 = 180 ∧
  lutzConjecture22FaceCount K 3 = 90 ∧
  (∀ s ∈ K.faces, s.card ≤ 4)

/-- The barycentric realization with the topology inherited from the real coordinate space. -/
abbrev LutzConjecture22Realization (K : LutzConjecture22Complex) :=
  {x : Fin 15 → ℝ //
    (∀ v, 0 ≤ x v) ∧
    (∑ v : Fin 15, x v) = 1 ∧
    (∃ s ∈ K.faces, ∀ v, x v ≠ 0 → v ∈ s)}

/-- The product of three unit circles, with the product topology. -/
abbrev LutzConjecture22ThreeTorus := Fin 3 → ↥(Metric.sphere (0 : ℂ) 1)

/-- A vertex permutation matches the faces in both directions. -/
def LutzConjecture22SimpliciallyIsomorphic (K L : LutzConjecture22Complex) : Prop :=
  ∃ e : Equiv.Perm (Fin 15), ∀ s : Finset (Fin 15),
    s ∈ K.faces ↔ s.map e.toEmbedding ∈ L.faces

/-- The uniqueness statement of Lutz's Conjecture 22. -/
def wishpool_target_prop : Prop :=
  ∀ K L : LutzConjecture22Complex,
    LutzConjecture22HasSpecifiedFVector K →
    LutzConjecture22HasSpecifiedFVector L →
    Nonempty (LutzConjecture22Realization K ≃ₜ LutzConjecture22ThreeTorus) →
    Nonempty (LutzConjecture22Realization L ≃ₜ LutzConjecture22ThreeTorus) →
    LutzConjecture22SimpliciallyIsomorphic K L
