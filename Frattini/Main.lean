module

public import Frattini.Embedding

/-! # The Frattini subgroup of a locally free group -/

@[expose] public section

open Subgroup Cardinal Equiv.Perm
open scoped commutatorElement

universe u

variable {G : Type u} [Group G]

/-- Two elements of a locally free group that do not commute generate a subgroup that violates a
law of soluble matrix groups. -/
theorem IsLocallyFreeGroup.exists_law_ne_one (hG : IsLocallyFreeGroup G) {a b : G}
    (hab : a * b ≠ b * a) {P : Subgroup G} (ha : a ∈ P) (hb : b ∈ P) :
    ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, ∃ s ∈ P, ⁅⁅p ^ 2, q ^ 2⁆, ⁅r ^ 2, s ^ 2⁆⁆ ≠ 1 := by
  classical
  have hle : closure {a, b} ≤ P := (closure_le _).mpr (by rintro x (rfl | rfl) <;> assumption)
  obtain ⟨α, _, i, hi, hr⟩ := hG.exists_freeGroup (F := closure {a, b})
    (isMulFG_iff.mpr ⟨{a, b}, by simp⟩)
  have hα : Nontrivial α := by
    by_contra hα
    rw [not_nontrivial_iff_subsingleton] at hα
    obtain ⟨x, rfl⟩ : a ∈ i.range := hr ▸ subset_closure (.inl rfl)
    obtain ⟨y, rfl⟩ : b ∈ i.range := hr ▸ subset_closure (.inr rfl)
    exact hab (by rw [← map_mul, ← map_mul, FreeGroup.mul_comm_of_subsingleton x y])
  obtain ⟨s, t, hst⟩ := exists_pair_ne α
  let ψ : FreeGroup α →* Equiv.Perm (Fin 5) := FreeGroup.lift fun x ↦
    if x = s then finRotate 5 else Equiv.swap 0 (finRotate 5 0)
  have hψ : Function.Surjective ψ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff,
      ← closure_cycle_adjacent_swap (isCycle_finRotate (n := 3)) support_finRotate 0, closure_le]
    rintro x (rfl | rfl)
    · exact ⟨.of s, by simp [ψ]⟩
    · exact ⟨.of t, by simp [ψ, hst.symm]⟩
  obtain ⟨p, hp⟩ := hψ c[0, 1, 2]
  obtain ⟨q, hq⟩ := hψ c[2, 3, 4]
  obtain ⟨r, hr'⟩ := hψ c[0, 1, 3]
  obtain ⟨v, hv⟩ := hψ c[1, 2, 4]
  have hmem : ∀ x, i x ∈ P := fun x ↦ hle (hr ▸ ⟨x, rfl⟩)
  refine ⟨i p, hmem p, i q, hmem q, i r, hmem r, i v, hmem v, fun h ↦ ?_⟩
  simp only [← map_pow, ← map_commutatorElement] at h
  have h1 := congrArg ψ (hi (h.trans (map_one i).symm))
  simp only [map_commutatorElement, map_pow, hp, hq, hr', hv, map_one] at h1
  exact absurd h1 (by decide +kernel)

/-- In a non-abelian locally free group, for `x ≠ 1` some subgroup omits `x` and generates the
group together with `x`. -/
theorem IsLocallyFreeGroup.exists_notMem_sup_eq_top (hG : IsLocallyFreeGroup G)
    (hna : ¬ IsMulCommutative G) {x : G} (hx : x ≠ 1) :
    ∃ H : Subgroup G, x ∉ H ∧ H ⊔ zpowers x = ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ : ∃ a b : G, a * b ≠ b * a := by
    by_contra! h
    exact hna ⟨⟨h⟩⟩
  rcases le_or_gt #G ℵ₀ with hc | hc
  · have : Countable G := mk_le_aleph0_iff.mp hc
    exact exists_notMem_sup_eq_top_of_countable hG hab hx
  let P₀ : Subgroup G := closure {a, b, x}
  have hsmall : #P₀ < #G := mk_closure_lt hc ((lt_aleph0_of_finite _).trans hc)
  obtain ⟨L, _, _, ι, hι, hneg⟩ := hG.exists_embedding
  refine exists_notMem_sup_eq_top_of_freeLetters hc P₀ hsmall (fun P hP hPG ↦ ?_)
    (subset_closure (by simp)) hx
  exact exists_isFreeLetter ι hι hneg hc hPG (hG.exists_law_ne_one hab
    (hP (subset_closure (by simp))) (hP (subset_closure (by simp))))

/-- Every non-abelian locally free group has trivial Frattini subgroup. -/
theorem frattini_eq_bot_of_locallyFree {G : Type u} [Group G] (hloc : IsLocallyFreeGroup G)
    (hnonab : ¬ IsMulCommutative G) : frattini G = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  by_contra hx1
  obtain ⟨H, hxH, hH⟩ := hloc.exists_notMem_sup_eq_top hnonab (x := x) hx1
  obtain ⟨M, hHM, hM⟩ := zorn_le_nonempty₀ {M : Subgroup G | x ∉ M} (fun c hc hchain K hK ↦ by
    refine ⟨sSup c, ?_, fun N hN ↦ le_sSup hN⟩
    rw [Set.mem_ofPred_eq, mem_sSup_of_directedOn ⟨K, hK⟩ hchain.directedOn]
    rintro ⟨N, hN, hxN⟩
    exact hc hN hxN) H hxH
  refine hM.prop (frattini_le_coatom ⟨fun h ↦ hM.prop (by rw [h]; exact mem_top x), fun N hN ↦ ?_⟩ hx)
  have hxN : x ∈ N := by
    by_contra h
    exact hN.not_ge (hM.le_of_ge h hN.le)
  rw [eq_top_iff, ← hH]
  exact sup_le (hHM.trans hN.le) (zpowers_le.mpr hxN)

/-- No locally free non-abelian group has non-trivial Frattini subgroup. -/
theorem not_exists_locallyFree_nonabelian_nontrivial_frattini :
    ¬ ∃ (G : Type u) (_ : Group G),
      IsLocallyFreeGroup G ∧ ¬ IsMulCommutative G ∧ frattini G ≠ ⊥ := by
  rintro ⟨G, _, h1, h2, h3⟩
  exact h3 (frattini_eq_bot_of_locallyFree h1 h2)
