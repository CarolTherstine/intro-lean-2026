--IS-A relationship
structure Vertex where
  id : Nat
  out_edges : List Nat
deriving DecidableEq

structure Graph where
  vertices : List Vertex
deriving DecidableEq

--================================================================
--                HELPER FUNCTIONS
--================================================================
inductive Reaches (g : Graph) : Vertex → Vertex → Prop where
  | basis : ∀ x y, x ∈ g.vertices → y ∈ g.vertices → y.id ∈ x.out_edges → Reaches g x y
  | step : ∀ x y z,
      x ∈ g.vertices →
      y ∈ g.vertices →
      z ∈ g.vertices →
      y.id ∈ x.out_edges →
      Reaches g y z →
      Reaches g x z

--Como n colocamos como uma lista finita e identificavel, precisamos provar que eles estao dentro do vertices
theorem reaches_inv (g : Graph) (x y : Vertex) :
    Reaches g x y → x ∈ g.vertices ∧ y ∈ g.vertices := by
  intro h; cases h with
  | basis _ _ hx hy => exact ⟨hx, hy⟩
  | step _ _ _ hx _ hy => exact ⟨hx, hy⟩

theorem Reaches.trans {g : Graph} {x y z : Vertex}
    (h1 : Reaches g x y) (h2 : Reaches g y z) : Reaches g x z := by
  revert h2
  induction h1 with
  | basis _ _ hx hy hedge =>
    intro h2
    exact Reaches.step _ _ _ hx hy (reaches_inv g _ _ h2).2 hedge h2
  | step _ w _ hx hw _ hedge _ ih =>
    intro h2
    exact Reaches.step _ _ _ hx hw (reaches_inv g _ _ h2).2 hedge (ih h2)

def Asymmetry (g  : Graph) : Prop :=
  ∀ x y : Vertex,
  Reaches g x y  → ¬ Reaches g y x

def Transitivity (g  : Graph) : Prop :=
  ∀ x y z: Vertex, Reaches g x y → Reaches g y z → Reaches g x z

def Irreflexive (g  : Graph) : Prop :=
  ∀ x : Vertex, x ∈ g.vertices →
  ¬ x.id ∈ x.out_edges

def Acyclic (g : Graph) : Prop :=
  ∀ x : Vertex, ¬ Reaches g x x

theorem acyclic_with_irrefl_trans_asym :
  ∀ g : Graph, Acyclic g ↔ Asymmetry g ∧ Irreflexive g ∧ Transitivity g :=by
  intro g
  constructor
  · unfold Acyclic Asymmetry Irreflexive Transitivity
    intro h
    refine ⟨?_, ?_, ?_⟩
    .
      intro x y hxy hyx
      exact h x (Reaches.trans hxy hyx)
    . intro x hx hedge
      exact h x (Reaches.basis x x hx hx hedge)
    .
      intro x y z hxy hyz
      exact Reaches.trans hxy hyz
  .
    unfold Acyclic Asymmetry Irreflexive Transitivity
    rintro ⟨hasym, -, -⟩ x hxx
    exact hasym x x hxx hxx

--================================================================


def wordnetISA : Graph where
  vertices :=
    [ { id := 0, out_edges := [1] }
    , { id := 1, out_edges := [2] }
    , { id := 2, out_edges := [3] }
    , { id := 3, out_edges := [4] }
    , { id := 4, out_edges := [5] }
    , { id := 5, out_edges := [6, 7] }
    , { id := 6, out_edges := [] }
    , { id := 7, out_edges := [] }
    ]

def level (n : Nat) : Nat := n

theorem wordnetISA_edge_increases_level
    (v : Vertex) (hv : v ∈ wordnetISA.vertices)
    (e : Nat) (he : e ∈ v.out_edges) :
    level v.id < level e := by
  simp [wordnetISA] at hv
  rcases hv with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · subst h0; simp [level] at he ⊢; omega
  · subst h1; simp [level] at he ⊢; omega
  · subst h2; simp [level] at he ⊢; omega
  · subst h3; simp [level] at he ⊢; omega
  · subst h4; simp [level] at he ⊢; omega
  · subst h5; simp [level] at he ⊢; rcases he with he | he <;> omega
  · subst h6; simp at he
  · subst h7; simp at he

theorem wordnetISA_reaches_increases_level
    {x y : Vertex} (h : Reaches wordnetISA x y) :
    level x.id < level y.id := by
  induction h with
  | basis u v hu hv hedge =>
    exact wordnetISA_edge_increases_level u hu v.id hedge
  | step u v w hu hv hw hedge hr ih =>
    exact Nat.lt_trans
      (wordnetISA_edge_increases_level u hu v.id hedge) ih

theorem wordnetISA_acyclic : Acyclic wordnetISA := by
  intro x hxx
  exact Nat.lt_irrefl _ (wordnetISA_reaches_increases_level hxx)

--================================================================

def G : Graph :=
  { vertices :=
    [ { id := 0, out_edges :=
        [1]}
    , { id := 1,out_edges := [
2]}
    , { id := 2, out_edges := [] } ] }


#check @Reaches.step G G.vertices[0] G.vertices[1] G.vertices[2]

example : Reaches G G.vertices[0] G.vertices[2] := by
  apply @Reaches.step G G.vertices[0] G.vertices[1] G.vertices[2]
  · decide
  · decide
  · decide
  · decide
  · apply @Reaches.basis G G.vertices[1] G.vertices[2]
    . decide
    . decide
    . decide
