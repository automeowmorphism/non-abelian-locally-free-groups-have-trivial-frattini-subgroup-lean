module

public import Mathlib

/-! # Choosing free letters one after another -/

@[expose] public section

open Cardinal Subgroup

universe u

variable {G : Type u} [Group G]

/-- `b` is a free letter over `P`: maps on `P` and values for `b` can be prescribed freely. -/
def IsFreeLetter (P : Subgroup G) (b : G) : Prop :=
  ∀ (T : Type u) [Group T] (f : P →* T) (t : T),
    ∃ F : (P ⊔ zpowers b : Subgroup G) →* T,
      (∀ p : P, F ⟨p, le_sup_left (a := P) p.2⟩ = f p) ∧
        F ⟨b, le_sup_right (a := P) (mem_zpowers b)⟩ = t

/-- Adjoining `b` and the conjugate of `g` by `x * b` to `H` does not bring in `x`. -/
theorem IsFreeLetter.notMem {P : Subgroup G} {b : G} (hb : IsFreeLetter P b) {H : Subgroup G}
    (hHP : H ≤ P) {x g : G} (hxP : x ∈ P) (hgP : g ∈ P) (hx : x ∉ H) :
    x ∉ H ⊔ closure {b, x * b * g * (x * b)⁻¹} := by
  classical
  let K : Subgroup P := H.subgroupOf P
  let X : P := ⟨x, hxP⟩
  have hXK : X ∉ K := fun h ↦ hx (mem_subgroupOf.mp h)
  let f : P →* Equiv.Perm (Option (P ⧸ K)) :=
    { toFun := fun p ↦ Equiv.optionCongr (MulAction.toPerm p)
      map_one' := by ext a; cases a <;> simp
      map_mul' := fun p q ↦ by ext a; cases a <;> simp [mul_smul] }
  let o : Option (P ⧸ K) := some (QuotientGroup.mk 1)
  let z : Option (P ⧸ K) := some (QuotientGroup.mk X⁻¹)
  have hzo : o ≠ z := by
    intro h
    have h' := QuotientGroup.eq.mp (Option.some.inj h)
    simp only [inv_one, one_mul, inv_mem_iff] at h'
    exact hXK h'
  obtain ⟨F, hF, hFb⟩ := hb _ f (Equiv.swap none z)
  have hsub : H ⊔ closure {b, x * b * g * (x * b)⁻¹} ≤ P ⊔ zpowers b := by
    have h1 : b ∈ P ⊔ zpowers b := le_sup_right (a := P) (mem_zpowers b)
    have h2 : x * b ∈ P ⊔ zpowers b := mul_mem (le_sup_left (a := P) hxP) h1
    refine sup_le (hHP.trans le_sup_left) ((closure_le _).mpr ?_)
    rintro y (rfl | rfl)
    · exact h1
    · exact mul_mem (mul_mem h2 (le_sup_left (a := P) hgP)) (inv_mem h2)
  let S : Subgroup G :=
    ((MulAction.stabilizer (Equiv.Perm (Option (P ⧸ K))) o).comap F).map (Subgroup.subtype _)
  have hbo : (Equiv.swap none z) o = o := Equiv.swap_apply_of_ne_of_ne (by simp [o]) hzo
  have hle : H ⊔ closure {b, x * b * g * (x * b)⁻¹} ≤ S := by
    refine sup_le ?_ ((closure_le _).mpr ?_)
    · intro h hh
      refine ⟨⟨h, le_sup_left (a := P) (hHP hh)⟩, ?_, rfl⟩
      change F _ o = o
      rw [hF ⟨h, hHP hh⟩]
      change some (QuotientGroup.mk (⟨h, hHP hh⟩ * 1 : P)) = some (QuotientGroup.mk 1)
      refine congrArg some (QuotientGroup.eq.mpr ?_)
      simpa [K, mem_subgroupOf] using hh
    · rintro y (rfl | rfl)
      · exact ⟨⟨y, _⟩, by change F _ o = o; rw [hFb, hbo], rfl⟩
      · let B : (P ⊔ zpowers b : Subgroup G) := ⟨b, le_sup_right (a := P) (mem_zpowers b)⟩
        let X' : (P ⊔ zpowers b : Subgroup G) := ⟨x, le_sup_left (a := P) hxP⟩
        let g' : (P ⊔ zpowers b : Subgroup G) := ⟨g, le_sup_left (a := P) hgP⟩
        refine ⟨X' * B * g' * (X' * B)⁻¹, ?_, rfl⟩
        change F _ o = o
        have e1 : F X' = f X := hF X
        have e2 : F g' = f ⟨g, hgP⟩ := hF ⟨g, hgP⟩
        have e3 : F B = Equiv.swap none z := hFb
        have e4 : (f X)⁻¹ o = z := by
          rw [← map_inv]; simp [f, o, z]
        have e5 : (f X) z = o := by rw [← e4]; simp
        simp only [map_mul, map_inv, mul_inv_rev, e1, e2, e3, Equiv.Perm.mul_apply, e4,
          Equiv.swap_inv, Equiv.swap_apply_right]
        have : f ⟨g, hgP⟩ none = none := by simp [f]
        rw [this, Equiv.swap_apply_left, e5]
  intro hmem
  obtain ⟨y, hy, hyx⟩ := hle hmem
  have : y = ⟨x, le_sup_left (a := P) hxP⟩ := Subtype.ext hyx
  subst this
  have h1 : F _ o = o := hy
  rw [hF X] at h1
  have h2 := QuotientGroup.eq.mp (Option.some.inj h1)
  apply hXK
  simpa using h2

theorem mk_closure_lt {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {s : Set G} (hs : #s < κ) :
    #(closure s) < κ := by
  have h1 : #(closure s) ≤ #(FreeGroup s) := by
    rw [FreeGroup.closure_eq_range]
    exact mk_range_le (f := FreeGroup.lift ((↑) : s → G))
  refine h1.trans_lt ?_
  rcases isEmpty_or_nonempty s with h | h
  · exact (le_one_iff_subsingleton.mpr inferInstance).trans_lt (one_lt_aleph0.trans hκ)
  · rw [mk_freeGroup]
    exact max_lt hs hκ

/-- A sequence of free letters, each over the earlier ones and the earlier elements of `G`. -/
theorem exists_freeLetters (hG : ℵ₀ < #G) (P₀ : Subgroup G)
    (hP₀ : #P₀ < #G) (h : ∀ P : Subgroup G, P₀ ≤ P → #P < #G → ∃ b, IsFreeLetter P b) :
    ∃ (I : Type u) (_ : LinearOrder I) (e b : I → G) (P : I → Subgroup G),
      Function.Surjective e ∧ ∀ i, P₀ ≤ P i ∧ e i ∈ P i ∧
        (∀ j < i, e j ∈ P i ∧ b j ∈ P i) ∧ IsFreeLetter (P i) (b i) := by
  classical
  let I := (#G).ord.ToType
  obtain ⟨e⟩ : Nonempty (I ≃ G) := Cardinal.eq.mp (by simp [I])
  have key : ∀ i : I, ∀ rec : (∀ j, j < i → G), ∃ y : G,
      IsFreeLetter (closure ((P₀ : Set G) ∪ e '' Set.Iic i ∪
        Set.range fun j : Set.Iio i ↦ rec j j.2)) y := by
    intro i rec
    have hIio : #(Set.Iio i) < #G := by
      have := mk_Iio_lt i (by simp [I])
      simpa [I] using this
    have hIic : #(Set.Iic i) < #G := by
      rw [← Set.insert_Iio]
      exact (mk_insert_le).trans_lt (add_lt_of_lt hG.le hIio (one_lt_aleph0.trans hG))
    refine h _ (fun p hp ↦ subset_closure (.inl (.inl hp))) (mk_closure_lt hG ?_)
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hG.le ?_ (mk_range_le.trans_lt hIio))
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hG.le hP₀ (mk_image_le.trans_lt hIic))
  choose c hc using key
  let b : I → G := wellFounded_lt.fix c
  have hb : ∀ i, b i = c i fun j _ ↦ b j := fun i ↦ wellFounded_lt.fix_eq c i
  clear_value b
  refine ⟨I, inferInstance, e, b, fun i ↦ closure ((P₀ : Set G) ∪ e '' Set.Iic i ∪
    Set.range fun j : Set.Iio i ↦ b j), e.surjective, fun i ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun p hp ↦ subset_closure (.inl (.inl hp))
  · exact subset_closure (.inl (.inr ⟨i, Set.mem_Iic.mpr le_rfl, rfl⟩))
  · exact fun j hj ↦ ⟨subset_closure (.inl (.inr ⟨j, hj.le, rfl⟩)),
      subset_closure (.inr ⟨⟨j, hj⟩, rfl⟩)⟩
  · have := hc i fun j _ ↦ b j
    rwa [← hb i] at this

/-- If every small subgroup containing `P₀` has a free letter, then for `1 ≠ x ∈ P₀` some
subgroup omits `x` and generates the group together with `x`. -/
theorem exists_notMem_sup_eq_top_of_freeLetters (hG : ℵ₀ < #G) (P₀ : Subgroup G)
    (hP₀ : #P₀ < #G) (h : ∀ P : Subgroup G, P₀ ≤ P → #P < #G → ∃ b, IsFreeLetter P b)
    {x : G} (hxP : x ∈ P₀) (hx : x ≠ 1) : ∃ H : Subgroup G, x ∉ H ∧ H ⊔ zpowers x = ⊤ := by
  classical
  obtain ⟨I, _, e, b, P, he, hP⟩ := exists_freeLetters hG P₀ hP₀ h
  let r (i : I) : G := x * b i * e i * (x * b i)⁻¹
  let H (s : Finset I) : Subgroup G := ⨆ i ∈ s, closure {b i, r i}
  have hH : ∀ s : Finset I, x ∉ H s := by
    intro s
    induction s using Finset.induction_on_max with
    | empty => simpa [H] using hx
    | insert a s hs ih =>
      obtain ⟨h0, h1, h2, h3⟩ := hP a
      have hle : H s ≤ P a := by
        refine iSup₂_le fun i hi ↦ (closure_le _).mpr ?_
        obtain ⟨h4, h5⟩ := h2 i (hs i hi)
        rintro y (rfl | rfl)
        · exact h5
        · exact mul_mem (mul_mem (mul_mem (h0 hxP) h5) h4) (inv_mem (mul_mem (h0 hxP) h5))
      have := h3.notMem hle (h0 hxP) h1 ih
      simp only [H, Finset.iSup_insert]
      rwa [sup_comm]
  refine ⟨⨆ s : Finset I, H s, ?_, ?_⟩
  · rw [mem_iSup_of_directed]
    · simpa using hH
    · intro s t
      exact ⟨s ∪ t, iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_union_left _ hi) le_rfl,
        iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_union_right _ hi) le_rfl⟩
  · rw [eq_top_iff]
    intro g _
    obtain ⟨i, rfl⟩ := he g
    have h0 : closure {b i, r i} ≤ (⨆ s : Finset I, H s) ⊔ zpowers x :=
      le_trans (le_trans (le_iSup₂_of_le i (Finset.mem_singleton_self i) le_rfl)
        (le_iSup H {i})) le_sup_left
    have h1 := h0 (subset_closure (.inl rfl))
    have h2 := h0 (subset_closure (.inr rfl))
    have h3 : x ∈ (⨆ s : Finset I, H s) ⊔ zpowers x :=
      le_sup_right (a := ⨆ s : Finset I, H s) (mem_zpowers x)
    have : e i = (x * b i)⁻¹ * r i * (x * b i) := by simp only [r]; group
    rw [this]
    exact mul_mem (mul_mem (inv_mem (mul_mem h3 h1)) h2) (mul_mem h3 h1)
