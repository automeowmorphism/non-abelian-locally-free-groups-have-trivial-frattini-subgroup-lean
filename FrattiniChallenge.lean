module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-! # Non-abelian locally free groups have trivial Frattini subgroup: the statement -/

@[expose] public section

universe u

/-- A group is locally free if every finitely generated subgroup is free. -/
def IsLocallyFreeGroup (G : Type u) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → IsFreeGroup H

/-- Every non-abelian locally free group has trivial Frattini subgroup. -/
theorem frattini_eq_bot_of_locallyFree {G : Type u} [Group G] (hloc : IsLocallyFreeGroup G)
    (hnonab : ¬ IsMulCommutative G) : frattini G = ⊥ := by
  sorry

/-- No locally free non-abelian group has non-trivial Frattini subgroup. -/
theorem not_exists_locallyFree_nonabelian_nontrivial_frattini :
    ¬ ∃ (G : Type u) (_ : Group G),
      IsLocallyFreeGroup G ∧ ¬ IsMulCommutative G ∧ frattini G ≠ ⊥ := by
  sorry
