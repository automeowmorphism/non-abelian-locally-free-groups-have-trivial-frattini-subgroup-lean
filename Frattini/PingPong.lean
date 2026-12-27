module

public import Frattini.Recursion
public import Frattini.Directions

/-! # A free letter from a ping-pong configuration -/

@[expose] public section

open Subgroup

universe u

theorem isFreeLetter_of_pingPong {G : Type u} [Group G] {Ω : Type*} [MulAction G Ω]
    {P : Subgroup G} {b : G} {N A B : Set Ω} {y : Ω} (hy : y ∈ N \ (A ∪ B))
    (hAB : Disjoint A B) (hAN : A ⊆ N) (hBN : B ⊆ N)
    (hP : ∀ p ∈ P, p ≠ 1 → ∀ v ∈ A ∪ B, p • v ∈ N \ (A ∪ B))
    (hb : ∀ v ∈ N, v ∉ B → b • v ∈ A) (hb' : ∀ v ∈ N, v ∉ A → b⁻¹ • v ∈ B) :
    IsFreeLetter P b := by
  classical
  have hpos : ∀ n : ℕ, ∀ v ∈ N \ (A ∪ B), b ^ (n + 1) • v ∈ A ∧ b⁻¹ ^ (n + 1) • v ∈ B := by
    intro n v hv
    induction n with
    | zero => simpa using ⟨hb v hv.1 fun h ↦ hv.2 (.inr h), hb' v hv.1 fun h ↦ hv.2 (.inl h)⟩
    | succ n ih =>
      constructor
      · rw [pow_succ', mul_smul]
        exact hb _ (hAN ih.1) (Set.disjoint_left.mp hAB ih.1)
      · rw [pow_succ', mul_smul]
        exact hb' _ (hBN ih.2) (Set.disjoint_right.mp hAB ih.2)
  have hz : ∀ n : ℤ, n ≠ 0 → ∀ v ∈ N \ (A ∪ B), b ^ n • v ∈ A ∪ B := by
    intro n hn v hv
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by simpa using hn)
      rw [zpow_natCast]
      exact .inl (hpos m v hv).1
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by simpa using hn)
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact .inr (hpos m v hv).2
  intro T _ f t
  let M : Bool → GrpCat.{u} := fun i ↦ cond i (GrpCat.of P) (GrpCat.of (ULift (Multiplicative ℤ)))
  let φ : ∀ i, M i →* G := fun i ↦ match i with
    | true => P.subtype
    | false => (zpowersHom G b).comp MulEquiv.ulift.toMonoidHom
  let ψ : ∀ i, M i →* T := fun i ↦ match i with
    | true => f
    | false => (zpowersHom T t).comp MulEquiv.ulift.toMonoidHom
  let S : Bool → Set Ω := fun i ↦ cond i (N \ (A ∪ B)) (A ∪ B)
  have hinj : Function.Injective (Monoid.CoprodI.lift φ) := by
    refine Monoid.CoprodI.lift_injective_of_ping_pong φ (.inr ⟨false, ?_⟩) S ?_ ?_ ?_
    · have : Infinite (M false) := inferInstanceAs (Infinite (ULift (Multiplicative ℤ)))
      exact (Cardinal.ofNat_lt_aleph0 (n := 3)).le.trans (Cardinal.aleph0_le_mk _)
    · rintro (_ | _)
      · exact ⟨_, .inl (hb y hy.1 fun h ↦ hy.2 (.inr h))⟩
      · exact ⟨y, hy⟩
    · rintro (_ | _) (_ | _) hij
      · exact absurd rfl hij
      · exact Set.disjoint_sdiff_right
      · exact Set.disjoint_sdiff_left
      · exact absurd rfl hij
    · rintro (_ | _) (_ | _) hij
      · exact absurd rfl hij
      · rintro ⟨n⟩ hn _ ⟨v, hv, rfl⟩
        refine hz n.toAdd (fun h ↦ hn ?_) v hv
        change ULift.up n = ULift.up 1
        rw [← ofAdd_toAdd n, h, ofAdd_zero]
      · rintro p hp _ ⟨v, hv, rfl⟩
        exact hP p.1 p.2 (fun h ↦ hp (Subtype.ext h)) v hv
      · exact absurd rfl hij
  have hle : P ⊔ zpowers b ≤ (Monoid.CoprodI.lift φ).range := by
    refine sup_le (fun p hp ↦ ⟨.of (i := true) ⟨p, hp⟩, ?_⟩) ?_
    · rw [Monoid.CoprodI.lift_of]; rfl
    · rw [zpowers_le]
      exact ⟨.of (i := false) ⟨.ofAdd 1⟩, by rw [Monoid.CoprodI.lift_of]; exact zpow_one b⟩
  let e := MonoidHom.ofInjective hinj
  have he : ∀ (g : G) (hg : g ∈ P ⊔ zpowers b) (w), Monoid.CoprodI.lift φ w = g →
      e.symm (inclusion hle ⟨g, hg⟩) = w := by
    rintro g hg w rfl
    rw [MulEquiv.symm_apply_eq]; rfl
  refine ⟨(Monoid.CoprodI.lift ψ).comp (e.symm.toMonoidHom.comp (inclusion hle)), fun p ↦ ?_, ?_⟩
  · change Monoid.CoprodI.lift ψ (e.symm _) = _
    rw [he p.1 _ (.of (i := true) p) (by rw [Monoid.CoprodI.lift_of]; rfl),
      Monoid.CoprodI.lift_of]
  · change Monoid.CoprodI.lift ψ (e.symm _) = _
    rw [he b _ (.of (i := false) ⟨.ofAdd 1⟩)
      (by rw [Monoid.CoprodI.lift_of]; exact zpow_one b), Monoid.CoprodI.lift_of]
    exact zpow_one t
