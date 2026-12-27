module

public import Mathlib

/-! # Maximal subgroups of free groups, and countable locally free groups -/

@[expose] public section

open Subgroup

section Separation

variable {α : Type*} {X : Type*} [MulAction (FreeGroup α) X]

/-- `ReachIn S o w`: reading the word `w` from `o` never leaves `S`. -/
inductive ReachIn (S : Set X) (o : X) : FreeGroup α → Prop
  | one : ReachIn S o 1
  | of_mul (a : α) (w) : ReachIn S o w → (FreeGroup.of a * w) • o ∈ S → ReachIn S o (.of a * w)
  | inv_mul (a : α) (w) :
      ReachIn S o w → ((FreeGroup.of a)⁻¹ * w) • o ∈ S → ReachIn S o ((.of a)⁻¹ * w)

theorem ReachIn.mono {S T : Set X} (h : S ⊆ T) {o : X} {w : FreeGroup α} (hw : ReachIn S o w) :
    ReachIn T o w := by
  induction hw with
  | one => exact .one
  | of_mul a w _ h1 ih => exact .of_mul a w ih (h h1)
  | inv_mul a w _ h1 ih => exact .inv_mul a w ih (h h1)

theorem ReachIn.mem {S : Set X} {o : X} (ho : o ∈ S) {w : FreeGroup α} (hw : ReachIn S o w) :
    w • o ∈ S := by
  cases hw with
  | one => simpa
  | of_mul a w _ h => exact h
  | inv_mul a w _ h => exact h

/-- Every point of `S` can be reached from `o` inside `S`. -/
def IsConnectedAt (S : Set X) (o : X) : Prop :=
  o ∈ S ∧ ∀ c ∈ S, ∃ w : FreeGroup α, ReachIn S o w ∧ w • o = c

theorem IsConnectedAt.insert {S : Set X} {o : X} (hS : IsConnectedAt (α := α) S o)
    {v : FreeGroup α} (hv : ReachIn (insert (v • o) S) o v) :
    IsConnectedAt (α := α) (insert (v • o) S) o := by
  refine ⟨.inr hS.1, ?_⟩
  rintro c (rfl | hc)
  · exact ⟨v, hv, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := hS.2 c hc
    exact ⟨u, hu.mono (Set.subset_insert _ _), rfl⟩

/-- A finite connected set can be enlarged so that a given word stays inside it. -/
theorem exists_reachIn {o : X} (w : FreeGroup α) :
    ∀ S : Finset X, IsConnectedAt (α := α) (S : Set X) o →
      ∃ T : Finset X, S ⊆ T ∧ IsConnectedAt (α := α) (T : Set X) o ∧ ReachIn (T : Set X) o w := by
  classical
  have step : ∀ (v w : FreeGroup α), (∀ T : Set X, ReachIn T o w → v • o ∈ T → ReachIn T o v) →
      (∀ S : Finset X, IsConnectedAt (α := α) (S : Set X) o →
        ∃ T : Finset X, S ⊆ T ∧ IsConnectedAt (α := α) (T : Set X) o ∧ ReachIn (T : Set X) o w) →
      ∀ S : Finset X, IsConnectedAt (α := α) (S : Set X) o →
        ∃ T : Finset X, S ⊆ T ∧ IsConnectedAt (α := α) (T : Set X) o ∧
          ReachIn (T : Set X) o v := by
    intro v w hvw ih S hS
    obtain ⟨T, hST, hT, hwT⟩ := ih S hS
    have hv : ReachIn (Insert.insert (v • o) (T : Set X)) o v :=
      hvw _ (hwT.mono (Set.subset_insert _ _)) (.inl rfl)
    refine ⟨Insert.insert (v • o) T, hST.trans (Finset.subset_insert _ _), ?_, ?_⟩
    · rw [Finset.coe_insert]; exact hT.insert hv
    · rw [Finset.coe_insert]; exact hv
  have h1 : ∀ S : Finset X, IsConnectedAt (α := α) (S : Set X) o →
      ∃ T : Finset X, S ⊆ T ∧ IsConnectedAt (α := α) (T : Set X) o ∧
        ReachIn (T : Set X) o (1 : FreeGroup α) := fun S hS ↦ ⟨S, subset_rfl, hS, .one⟩
  have : ∀ L : List (α × Bool), ∀ S : Finset X, IsConnectedAt (α := α) (S : Set X) o →
      ∃ T : Finset X, S ⊆ T ∧ IsConnectedAt (α := α) (T : Set X) o ∧
        ReachIn (T : Set X) o (FreeGroup.mk L) := by
    intro L
    induction L with
    | nil => exact h1
    | cons p L ih =>
      obtain ⟨a, _ | _⟩ := p
      · have e : FreeGroup.mk ((a, false) :: L) = (FreeGroup.of a)⁻¹ * FreeGroup.mk L := by
          simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.invRev]
        rw [e]
        exact step _ _ (fun T h h' ↦ .inv_mul a _ h h') ih
      · have e : FreeGroup.mk ((a, true) :: L) = FreeGroup.of a * FreeGroup.mk L := by
          simp [FreeGroup.of, FreeGroup.mul_mk]
        rw [e]
        exact step _ _ (fun T h h' ↦ .of_mul a _ h h') ih
  intro S hS
  simpa only [FreeGroup.mk_toWord] using this w.toWord S hS

/-- In an infinite transitive action a finite connected set can be enlarged to any larger size. -/
theorem exists_card_eq [Infinite X] [MulAction.IsPretransitive (FreeGroup α) X] {o : X}
    (S : Finset X) (hS : IsConnectedAt (α := α) (S : Set X) o) (n : ℕ) (hn : S.card ≤ n) :
    ∃ T : Finset X, S ⊆ T ∧ IsConnectedAt (α := α) (T : Set X) o ∧ T.card = n := by
  classical
  induction n, hn using Nat.le_induction with
  | base => exact ⟨S, subset_rfl, hS, rfl⟩
  | succ n _ ih =>
    obtain ⟨T, hST, hT, hc⟩ := ih
    have : ∃ v w : FreeGroup α, ReachIn (T : Set X) o w ∧
        ReachIn (Insert.insert (v • o) (T : Set X)) o v ∧ v • o ∉ T := by
      by_contra! hcon
      have hinv : ∀ a : α, ∀ c ∈ T, FreeGroup.of a • c ∈ T ∧ (FreeGroup.of a)⁻¹ • c ∈ T := by
        intro a c hc
        obtain ⟨w, hw, rfl⟩ := hT.2 c hc
        have hw' (y) := hw.mono (Set.subset_insert y _)
        refine ⟨?_, ?_⟩
        · rw [← mul_smul]
          exact hcon _ w hw (.of_mul a w (hw' _) (.inl rfl))
        · rw [← mul_smul]
          exact hcon _ w hw (.inv_mul a w (hw' _) (.inl rfl))
      have hall : ∀ w : FreeGroup α, ∀ c ∈ T, w • c ∈ T := by
        intro w
        induction w using FreeGroup.induction_on with
        | one => simp
        | of a => exact fun c hc ↦ (hinv a c hc).1
        | inv_of a _ => exact fun c hc ↦ (hinv a c hc).2
        | mul v w hv hw => exact fun c hc ↦ by rw [mul_smul]; exact hv _ (hw _ hc)
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset T
      obtain ⟨w, rfl⟩ := MulAction.exists_smul_eq (FreeGroup α) o y
      exact hy (hall w o hT.1)
    obtain ⟨v, w, hw, hv, hvT⟩ := this
    refine ⟨Insert.insert (v • o) T, hST.trans (Finset.subset_insert _ _), ?_, ?_⟩
    · rw [Finset.coe_insert]; exact hT.insert hv
    · rw [Finset.card_insert_of_notMem hvT, hc]

/-- Close up the partial action on a finite set to an action. -/
theorem exists_hom_perm (S : Finset X) (o : S) :
    ∃ φ : FreeGroup α →* Equiv.Perm S, ∀ w, ReachIn (S : Set X) (o : X) w →
      ((φ w o : S) : X) = w • (o : X) := by
  classical
  have key : ∀ a : α, ∃ π : Equiv.Perm S, ∀ c : S, ∀ h : FreeGroup.of a • (c : X) ∈ S,
      π c = ⟨_, h⟩ := by
    intro a
    let e : {c : S // FreeGroup.of a • (c : X) ∈ S} ≃
        {d : S // (FreeGroup.of a)⁻¹ • (d : X) ∈ S} :=
      { toFun := fun c ↦ ⟨⟨_, c.2⟩, by simp⟩
        invFun := fun d ↦ ⟨⟨_, d.2⟩, by simp⟩
        left_inv := fun c ↦ by simp
        right_inv := fun d ↦ by simp }
    exact ⟨e.extendSubtype, fun c h ↦ by exact Equiv.extendSubtype_apply_of_mem e c h⟩
  choose π hπ using key
  refine ⟨FreeGroup.lift π, fun w hw ↦ ?_⟩
  induction hw with
  | one => simp
  | of_mul a w _ h ih =>
    have h' : FreeGroup.of a • ((FreeGroup.lift π w o : S) : X) ∈ S := by
      rw [ih, ← mul_smul]; exact h
    rw [map_mul, Equiv.Perm.mul_apply, FreeGroup.lift_apply_of, hπ a _ h', mul_smul]
    simp [ih]
  | inv_mul a w _ h ih =>
    let d : S := ⟨_, h⟩
    have h' : FreeGroup.of a • (d : X) ∈ S := by simp [d, mul_smul, ← ih]
    have : π a d = FreeGroup.lift π w o := by
      rw [hπ a d h']; ext; simp [d, mul_smul, ih]
    rw [map_mul, Equiv.Perm.mul_apply, map_inv, FreeGroup.lift_apply_of, ← this]
    simp [d]

end Separation

/-- A finitely generated subgroup of infinite index in a free group lies in a subgroup of prime
index that omits a given element outside it. -/
theorem FreeGroup.exists_prime_index {α : Type*} (H : Subgroup (FreeGroup α)) (hH : H.FG)
    [Infinite (FreeGroup α ⧸ H)] {x : FreeGroup α} (hx : x ∉ H) :
    ∃ M : Subgroup (FreeGroup α), H ≤ M ∧ x ∉ M ∧ M.index.Prime := by
  classical
  obtain ⟨A, rfl⟩ := Subgroup.isMulFG_iff.mp hH
  set H := closure (A : Set (FreeGroup α))
  let o : FreeGroup α ⧸ H := QuotientGroup.mk 1
  have hw : ∀ w : FreeGroup α, w • o = QuotientGroup.mk w := fun w ↦ by
    change QuotientGroup.mk (w * 1) = _; rw [mul_one]
  have h0 : ∃ S : Finset (FreeGroup α ⧸ H), IsConnectedAt (α := α) (S : Set _) o ∧
      ∀ w ∈ insert x A, ReachIn (S : Set _) o w := by
    induction insert x A using Finset.induction_on with
    | empty =>
      refine ⟨{o}, ⟨by simp, fun c hc ↦ ⟨1, .one, ?_⟩⟩, by simp⟩
      simpa [eq_comm] using hc
    | insert w B _ ih =>
      obtain ⟨S, hS, hB⟩ := ih
      obtain ⟨T, hST, hT, hwT⟩ := exists_reachIn w S hS
      refine ⟨T, hT, fun v hv ↦ ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hwT
      · exact (hB v hv).mono (by exact_mod_cast hST)
  obtain ⟨S₀, hS₀, hA⟩ := h0
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes S₀.card
  obtain ⟨S, hSS, hS, hcard⟩ := exists_card_eq S₀ hS₀ p hp
  let o' : S := ⟨o, hS.1⟩
  obtain ⟨φ, hφ⟩ := exists_hom_perm (α := α) S o'
  let M := (MulAction.stabilizer (Equiv.Perm S) o').comap φ
  have hM : ∀ w, ReachIn (S : Set _) o w → (w ∈ M ↔ w ∈ H) := by
    intro w hwS
    change φ w o' = o' ↔ _
    rw [Subtype.ext_iff, hφ w hwS]
    change w • o = o ↔ _
    rw [hw, eq_comm, QuotientGroup.eq]
    simp
  have hA' : ∀ w ∈ insert x A, ReachIn (S : Set _) o w := fun w h ↦
    (hA w h).mono (by exact_mod_cast hSS)
  refine ⟨M, (closure_le _).mpr fun w h ↦ ?_, ?_, ?_⟩
  · exact (hM w (hA' w (Finset.mem_insert_of_mem h))).mpr (subset_closure h)
  · rwa [hM x (hA' x (Finset.mem_insert_self _ _))]
  · have : M.index = p := by
      let _ : MulAction (FreeGroup α) S := MulAction.compHom S φ
      have : MulAction.IsPretransitive (FreeGroup α) S := by
        refine (MulAction.isPretransitive_iff_base o').mpr fun c ↦ ?_
        obtain ⟨w, hwS, hwc⟩ := hS.2 c c.2
        exact ⟨w, Subtype.ext ((hφ w hwS).trans hwc)⟩
      have h1 := MulAction.index_stabilizer_of_transitive (FreeGroup α) o'
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hcard] at h1
      rw [← h1]
      rfl
    rwa [this]

section Index

variable {β : Type*} {X : Type*} [MulAction (FreeGroup β) X]

/-- The action on `X × ZMod 2` twisted by a choice of shifts for the generators. -/
def twist (δ : β → X → ZMod 2) : FreeGroup β →* Equiv.Perm (X × ZMod 2) :=
  FreeGroup.lift fun a ↦
    { toFun := fun p ↦ (FreeGroup.of a • p.1, p.2 + δ a p.1)
      invFun := fun p ↦ ((FreeGroup.of a)⁻¹ • p.1, p.2 - δ a ((FreeGroup.of a)⁻¹ • p.1))
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }

/-- The total shift along `w`, starting at `c`. -/
def shift (δ : β → X → ZMod 2) (w : FreeGroup β) (c : X) : ZMod 2 := (twist δ w (c, 0)).2

theorem twist_apply (δ : β → X → ZMod 2) (w : FreeGroup β) (c : X) (z : ZMod 2) :
    twist δ w (c, z) = (w • c, z + shift δ w c) := by
  have h : ∀ w : FreeGroup β, ∃ d : X → ZMod 2, ∀ c z, twist δ w (c, z) = (w • c, z + d c) := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => exact ⟨0, by simp⟩
    | of a => exact ⟨δ a, by simp [twist]⟩
    | inv_of a _ =>
      refine ⟨fun c ↦ - δ a ((FreeGroup.of a)⁻¹ • c), fun c z ↦ ?_⟩
      rw [map_inv, Equiv.Perm.inv_eq_iff_eq]
      simp [twist, add_assoc, CharTwo.add_self_eq_zero]
    | mul v w hv hw =>
      obtain ⟨d, hd⟩ := hv
      obtain ⟨e, he⟩ := hw
      exact ⟨fun c ↦ e c + d (w • c), fun c z ↦ by simp [he, hd, mul_smul, add_assoc]⟩
  obtain ⟨d, hd⟩ := h w
  simp [shift, hd]

theorem shift_mul (δ : β → X → ZMod 2) (v w : FreeGroup β) (c : X) :
    shift δ (v * w) c = shift δ w c + shift δ v (w • c) := by
  have : twist δ (v * w) (c, 0) = twist δ v (twist δ w (c, 0)) := by simp
  rw [twist_apply, twist_apply, twist_apply] at this
  simpa using congrArg Prod.snd this

theorem shift_of (δ : β → X → ZMod 2) (a : β) (c : X) : shift δ (.of a) c = δ a c := by
  simp [shift, twist]

/-- The index of a subgroup of a free group of rank at least two is at most the number of
generators of the subgroup. -/
theorem index_le_card [Finite β] [Nontrivial β] (A : Finset (FreeGroup β))
    [Finite (FreeGroup β ⧸ closure (A : Set (FreeGroup β)))] :
    (closure (A : Set (FreeGroup β))).index ≤ A.card := by
  classical
  set F := closure (A : Set (FreeGroup β))
  let o : FreeGroup β ⧸ F := QuotientGroup.mk 1
  have hsmul (w v : FreeGroup β) : w • (QuotientGroup.mk v : FreeGroup β ⧸ F) =
    QuotientGroup.mk (w * v) := rfl
  let D (δ : β → (FreeGroup β ⧸ F) → ZMod 2) :
      (A → ZMod 2) × ((FreeGroup β ⧸ F) → ZMod 2) :=
    (fun t ↦ shift δ t o, fun c ↦ shift δ c.out o)
  have hD : Function.Injective D := by
    intro δ ε h
    have h1 : ∀ t ∈ A, shift δ t o = shift ε t o := fun t ht ↦
      congrFun (congrArg Prod.fst h) ⟨t, ht⟩
    have h2 : ∀ c : FreeGroup β ⧸ F, shift δ c.out o = shift ε c.out o := fun c ↦
      congrFun (congrArg Prod.snd h) c
    have hfix : ∀ f ∈ F, f • o = o := fun f hf ↦ by
      rw [hsmul, eq_comm, QuotientGroup.eq]; simpa
    have h3 : ∀ f ∈ F, shift δ f o = shift ε f o := by
      intro f hf
      induction hf using closure_induction with
      | mem t ht => exact h1 t ht
      | one => simp [shift]
      | mul f g hf hg ihf ihg => rw [shift_mul, shift_mul, hfix g hg, ihf, ihg]
      | inv f hf ih =>
        have h4 (η : β → (FreeGroup β ⧸ F) → ZMod 2) : shift η f⁻¹ o = - shift η f o := by
          have := shift_mul η f⁻¹ f o
          rw [hfix f hf, inv_mul_cancel] at this
          rw [eq_neg_iff_add_eq_zero, add_comm, ← this]
          simp [shift]
        rw [h4, h4, ih]
    have h5 : ∀ w, shift δ w o = shift ε w o := by
      intro w
      obtain ⟨f, hf⟩ := QuotientGroup.mk_out_eq_mul F w
      have hw : w = (QuotientGroup.mk w : FreeGroup β ⧸ F).out * (f : FreeGroup β)⁻¹ := by
        rw [hf]; group
      rw [hw, shift_mul, shift_mul, hfix _ (inv_mem f.2), h2, h3 _ (inv_mem f.2)]
    funext a c
    have h6 (η : β → (FreeGroup β ⧸ F) → ZMod 2) :
        η a c = shift η (.of a * c.out) o - shift η c.out o := by
      rw [shift_mul, hsmul, mul_one, QuotientGroup.out_eq', shift_of]; ring
    rw [h6 δ, h6 ε, h5, h5]
  have hcard := Nat.card_le_card_of_injective D hD
  have hj : Nat.card (FreeGroup β ⧸ F) = F.index := rfl
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, hj, Nat.card_eq_fintype_card (α := A),
    Fintype.card_coe] at hcard
  rw [← pow_mul, ← pow_add, Nat.pow_le_pow_iff_right (by norm_num)] at hcard
  have hβ : 2 ≤ Nat.card β := Finite.one_lt_card
  nlinarith [Nat.mul_le_mul_left F.index hβ]

end Index

universe u

variable {G : Type u} [Group G]

/-- A group is locally free if every finitely generated subgroup is free. -/
def IsLocallyFreeGroup (G : Type u) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → IsFreeGroup H

theorem FreeGroup.mul_comm_of_subsingleton {α : Type*} [Subsingleton α] (u v : FreeGroup α) :
    u * v = v * u := by
  rcases isEmpty_or_nonempty α with h | ⟨⟨t⟩⟩
  · exact Subsingleton.elim _ _
  have h (w : FreeGroup α) : w ∈ zpowers (FreeGroup.of t) := by
    have : closure (Set.range (FreeGroup.of (α := α))) = ⊤ := FreeGroup.closure_range_of α
    have ht : Set.range (FreeGroup.of (α := α)) = {FreeGroup.of t} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨t, rfl⟩, ?_⟩
      rintro _ ⟨a, rfl⟩
      rw [Subsingleton.elim a t]
    rw [ht, ← zpowers_eq_closure] at this
    exact this ▸ mem_top w
  obtain ⟨m, hm⟩ := h u
  obtain ⟨n, hn⟩ := h v
  simp only [← hm, ← hn, ← zpow_add, add_comm]

theorem finite_of_fg_freeGroup {α : Type*} (h : Group.FG (FreeGroup α)) : Finite α := by
  classical
  obtain ⟨A, hA⟩ := Group.isMulFG_iff.mp h
  have h1 : Finite (α → Multiplicative (ZMod 2)) := by
    refine Finite.of_injective (β := A → Multiplicative (ZMod 2))
      (fun f t ↦ FreeGroup.lift f t) fun f g hfg ↦ ?_
    have : FreeGroup.lift f = FreeGroup.lift g :=
      MonoidHom.eq_of_eqOn_dense hA fun t ht ↦ congrFun hfg ⟨t, ht⟩
    exact FreeGroup.lift.injective this
  refine Finite.of_injective (β := α → Multiplicative (ZMod 2))
    (fun a ↦ Pi.mulSingle a (Multiplicative.ofAdd 1)) fun a b hab ↦ ?_
  by_contra hne
  have := congrFun hab a
  simp [Pi.mulSingle_eq_of_ne hne] at this

theorem IsLocallyFreeGroup.exists_freeGroup (hG : IsLocallyFreeGroup G) {F : Subgroup G}
    (hF : F.FG) : ∃ (α : Type u) (_ : Finite α) (i : FreeGroup α →* G),
      Function.Injective i ∧ i.range = F := by
  have := hG F hF
  let e : F ≃* FreeGroup (IsFreeGroup.Generators F) := IsFreeGroup.toFreeGroup F
  refine ⟨IsFreeGroup.Generators F, ?_, F.subtype.comp e.symm.toMonoidHom,
    F.subtype_injective.comp e.symm.injective, ?_⟩
  · exact finite_of_fg_freeGroup ((isMulFG_congr e).mp hF)
  · ext y
    constructor
    · rintro ⟨w, rfl⟩; exact (e.symm w).2
    · exact fun hy ↦ ⟨e ⟨y, hy⟩, by simp⟩

/-- A finitely generated `H ≤ F` of infinite index that omits `x ∈ F` can be enlarged so that it
still omits `x` and generates `F` together with `x`. -/
theorem exists_sup_zpowers_eq (hG : IsLocallyFreeGroup G) {H F : Subgroup G} (hF : F.FG)
    (hH : H.FG) (hHF : H ≤ F) (hidx : H.relIndex F = 0) {x : G} (hxF : x ∈ F) (hx : x ∉ H) :
    ∃ M : Subgroup G, H ≤ M ∧ M.FG ∧ x ∉ M ∧ M ⊔ zpowers x = F := by
  obtain ⟨α, _, i, hi, rfl⟩ := hG.exists_freeGroup hF
  obtain ⟨X, rfl⟩ := hxF
  have hmap : (H.comap i).map i = H := by rw [map_comap_eq, inf_eq_right.mpr hHF]
  have hidx' : (H.comap i).index = 0 := by rw [index_comap, hidx]
  have : Infinite (FreeGroup α ⧸ H.comap i) := by
    refine not_finite_iff_infinite.mp fun h ↦ ?_
    exact (index_ne_zero_of_finite (H := H.comap i)) hidx'
  have hfg : (H.comap i).FG :=
    (isMulFG_congr ((H.comap i).equivMapOfInjective i hi)).mpr (by rw [hmap]; exact hH)
  obtain ⟨M, hHM, hXM, hp⟩ := FreeGroup.exists_prime_index (H.comap i) hfg (x := X) (by simpa)
  have hM := isCoatom_of_index_prime hp
  have : M.FiniteIndex := ⟨hp.ne_zero⟩
  refine ⟨M.map i, ?_, ?_, ?_, ?_⟩
  · rw [← hmap]; exact map_mono hHM
  · exact (isMulFG_congr (M.equivMapOfInjective i hi)).mp (fg_of_index_ne_zero (H := M))
  · rwa [mem_map_iff_mem hi]
  · have : M ⊔ zpowers X = ⊤ := hM.2 _ (lt_of_le_not_ge le_sup_left fun h ↦
      hXM (h (le_sup_right (a := M) (mem_zpowers X))))
    rw [← MonoidHom.map_zpowers, ← Subgroup.map_sup, this, ← MonoidHom.range_eq_map]

/-- A non-abelian finitely generated subgroup has infinite index in a larger finitely generated
subgroup, unless the whole group is finitely generated. -/
theorem exists_relIndex_eq_zero (hG : IsLocallyFreeGroup G) (hfg : ¬ (⊤ : Subgroup G).FG)
    {F : Subgroup G} (hF : F.FG) {a b : G} (ha : a ∈ F) (hb : b ∈ F) (hab : a * b ≠ b * a) :
    ∃ F' : Subgroup G, F'.FG ∧ F ≤ F' ∧ F.relIndex F' = 0 := by
  classical
  by_contra! hcon
  obtain ⟨A, hA⟩ := isMulFG_iff.mp hF
  have hbound : ∀ F' : Subgroup G, F'.FG → F ≤ F' → F.relIndex F' ≤ A.card := by
    intro F' hF' hle
    have hne := hcon F' hF' hle
    obtain ⟨α, _, i, hi, rfl⟩ := hG.exists_freeGroup hF'
    have : Nontrivial α := by
      by_contra hα
      rw [not_nontrivial_iff_subsingleton] at hα
      obtain ⟨u, rfl⟩ := hle ha
      obtain ⟨v, rfl⟩ := hle hb
      apply hab
      rw [← map_mul, ← map_mul]
      congr 1
      exact FreeGroup.mul_comm_of_subsingleton u v
    have hB : closure ((A.preimage i hi.injOn : Finset _) : Set (FreeGroup α)) = F.comap i := by
      apply map_injective hi
      rw [MonoidHom.map_closure, map_comap_eq, inf_eq_right.mpr hle, Finset.coe_preimage,
        Set.image_preimage_eq_inter_range, Set.inter_eq_left.mpr, hA]
      exact fun y hy ↦ hle (hA ▸ subset_closure hy)
    rw [← index_comap] at hne ⊢
    rw [← hB] at hne ⊢
    have : Finite (FreeGroup α ⧸ closure ((A.preimage i hi.injOn : Finset _) :
        Set (FreeGroup α))) := by
      have : (closure ((A.preimage i hi.injOn : Finset _) : Set (FreeGroup α))).FiniteIndex :=
        ⟨hne⟩
      exact finite_quotient_of_finiteIndex
    exact (index_le_card _).trans (Finset.card_le_card_of_injOn i
      (fun y hy ↦ by simpa using hy) hi.injOn)
  let T : Set ℕ := {n | ∃ F' : Subgroup G, F'.FG ∧ F ≤ F' ∧ F.relIndex F' = n}
  have hT : T.Nonempty := ⟨_, F, hF, le_rfl, rfl⟩
  have hTb : BddAbove T := ⟨A.card, by rintro _ ⟨F', h1, h2, rfl⟩; exact hbound F' h1 h2⟩
  obtain ⟨F', hF', hle, hn⟩ := Nat.sSup_mem hT hTb
  obtain ⟨g, hg⟩ : ∃ g, g ∉ F' := by
    by_contra! h
    exact hfg ((eq_top_iff' F').mpr h ▸ hF')
  have hE : (F' ⊔ zpowers g).FG := by
    obtain ⟨B, hB⟩ := isMulFG_iff.mp hF'
    refine isMulFG_iff.mpr ⟨insert g B, ?_⟩
    rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, hB, ← zpowers_eq_closure, sup_comm]
  have h1 := relIndex_mul_relIndex F F' (F' ⊔ zpowers g) hle le_sup_left
  have h2 : F.relIndex (F' ⊔ zpowers g) ≤ F.relIndex F' := by
    rw [hn]
    exact le_csSup hTb ⟨_, hE, hle.trans le_sup_left, rfl⟩
  have h3 := hcon _ hE (hle.trans le_sup_left)
  have h4 : F'.relIndex (F' ⊔ zpowers g) = 1 := by
    have := hcon F' hF' hle
    rw [← h1] at h2 h3
    have h5 : F'.relIndex (F' ⊔ zpowers g) ≠ 0 := right_ne_zero_of_mul h3
    have h6 : F.relIndex F' * F'.relIndex (F' ⊔ zpowers g) ≤ F.relIndex F' * 1 := by simpa using h2
    have := Nat.le_of_mul_le_mul_left h6 (by lia)
    lia
  exact hg (relIndex_eq_one.mp h4 (le_sup_right (a := F') (mem_zpowers g)))

/-- In a countable non-abelian locally free group, for `x ≠ 1` some subgroup omits `x` and
generates the group together with `x`. -/
theorem exists_notMem_sup_eq_top_of_countable [Countable G] (hG : IsLocallyFreeGroup G)
    {a b : G} (hab : a * b ≠ b * a) {x : G} (hx : x ≠ 1) :
    ∃ H : Subgroup G, x ∉ H ∧ H ⊔ zpowers x = ⊤ := by
  classical
  have hinf : ∀ F : Subgroup G, a ∈ F → b ∈ F → F.FG → (⊥ : Subgroup G).relIndex F = 0 := by
    intro F ha hb hF
    rw [relIndex_bot_left, Nat.card_eq_zero]
    refine .inr (not_finite_iff_infinite.mp fun hfin ↦ hab ?_)
    obtain ⟨α, _, i, hi, rfl⟩ := hG.exists_freeGroup hF
    have : Finite (FreeGroup α) := Finite.of_injective i.rangeRestrict
      fun u v h ↦ hi (congrArg Subtype.val h)
    obtain ⟨u, rfl⟩ := ha
    rcases isEmpty_or_nonempty α with h | h
    · simp [Subsingleton.elim u 1]
    · exact (not_finite (FreeGroup α)).elim
  by_cases hfg : (⊤ : Subgroup G).FG
  · obtain ⟨M, -, -, h1, h2⟩ := exists_sup_zpowers_eq hG hfg (H := ⊥)
      (isMulFG_iff.mpr ⟨∅, by simp⟩) bot_le (hinf ⊤ trivial trivial hfg) (x := x) trivial
      (by simpa)
    exact ⟨M, h1, h2⟩
  let P (F : Subgroup G) (H : Subgroup G) : Prop :=
    F.FG ∧ a ∈ F ∧ b ∈ F ∧ H.FG ∧ x ∉ H ∧ H ⊔ zpowers x = F
  have hstart : ∃ F H, P F H := by
    let F := closure (({a, b, x} : Finset G) : Set G)
    have hF : F.FG := isMulFG_iff.mpr ⟨_, rfl⟩
    have ha : a ∈ F := subset_closure (by simp)
    have hb : b ∈ F := subset_closure (by simp)
    have hx' : x ∈ F := subset_closure (by simp)
    obtain ⟨M, -, h0, h1, h2⟩ := exists_sup_zpowers_eq hG hF (H := ⊥)
      (isMulFG_iff.mpr ⟨∅, by simp⟩) bot_le (hinf F ha hb hF) hx' (by simpa)
    exact ⟨F, M, hF, ha, hb, h0, h1, h2⟩
  have hstep : ∀ F H, P F H → ∀ g : G, ∃ F' H', P F' H' ∧ H ≤ H' ∧ g ∈ F' := by
    rintro F H ⟨hF, ha, hb, hH, hxH, hHF⟩ g
    obtain ⟨F₁, hF₁, hle, hidx⟩ := exists_relIndex_eq_zero hG hfg hF ha hb hab
    have hF₂ : (F₁ ⊔ zpowers g).FG := by
      obtain ⟨B, hB⟩ := isMulFG_iff.mp hF₁
      refine isMulFG_iff.mpr ⟨insert g B, ?_⟩
      rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, hB, ← zpowers_eq_closure, sup_comm]
    have hHF' : H ≤ F := hHF ▸ le_sup_left
    have hxF : x ∈ F := hHF ▸ le_sup_right (a := H) (mem_zpowers x)
    have hle₂ : F ≤ F₁ ⊔ zpowers g := hle.trans le_sup_left
    have hidx₂ : H.relIndex (F₁ ⊔ zpowers g) = 0 := by
      rw [← relIndex_mul_relIndex H F _ hHF' hle₂, ← relIndex_mul_relIndex F F₁ _ hle le_sup_left,
        hidx]
      simp
    obtain ⟨M, h1, h2, h3, h4⟩ := exists_sup_zpowers_eq hG hF₂ hH (hHF'.trans hle₂) hidx₂
      (hle₂ hxF) hxH
    exact ⟨_, M, ⟨hF₂, hle₂ ha, hle₂ hb, h2, h3, h4⟩, h1,
      le_sup_right (a := F₁) (mem_zpowers g)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let S := {p : Subgroup G × Subgroup G // P p.1 p.2}
  have hstep' : ∀ (n : ℕ) (s : S), ∃ t : S, s.1.2 ≤ t.1.2 ∧ e n ∈ t.1.1 := by
    intro n s
    obtain ⟨F, H, h1, h2, h3⟩ := hstep _ _ s.2 (e n)
    exact ⟨⟨(F, H), h1⟩, h2, h3⟩
  choose f hf₁ hf₂ using hstep'
  obtain ⟨F₀, H₀, h₀⟩ := hstart
  let s : ℕ → S := fun n ↦ Nat.rec ⟨(F₀, H₀), h₀⟩ f n
  have hmono : Monotone fun n ↦ (s n).1.2 := monotone_nat_of_le_succ fun n ↦ hf₁ n (s n)
  refine ⟨⨆ n, (s n).1.2, ?_, ?_⟩
  · rw [mem_iSup_of_directed hmono.directed_le]
    rintro ⟨n, hn⟩
    exact (s n).2.2.2.2.2.1 hn
  · rw [eq_top_iff]
    intro g _
    obtain ⟨n, rfl⟩ := he g
    have h1 : e n ∈ (s (n + 1)).1.1 := hf₂ n (s n)
    rw [← (s (n + 1)).2.2.2.2.2.2] at h1
    exact sup_le_sup_right (le_iSup (fun n ↦ (s n).1.2) (n + 1)) _ h1
