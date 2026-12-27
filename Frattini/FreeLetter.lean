module

public import Frattini.Reduction

/-! # Free letters over small subgroups of `SL₂` -/

@[expose] public section

open Matrix IsLocalRing Subgroup Cardinal
open scoped commutatorElement

universe u

set_option synthInstance.maxHeartbeats 200000 in
/-- A small set lies in a small algebraically closed subfield. -/
theorem exists_isAlgClosed_subfield {L : Type u} [Field L] [IsAlgClosed L] {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (S : Set L) (hS : #S < κ) :
    ∃ K : Subfield L, S ⊆ K ∧ IsAlgClosed K ∧ #K < κ := by
  let F := Subfield.closure S
  let A := algebraicClosure F L
  refine ⟨A.toSubfield, fun x hx ↦ ?_, (algebraicClosure.isAlgClosure F L).isAlgClosed, ?_⟩
  · exact A.algebraMap_mem ⟨x, Subfield.subset_closure hx⟩
  · have h1 : #F < κ := (Subfield.cardinalMk_closure_le_max S).trans_lt (max_lt hS hκ)
    have : Algebra.IsAlgebraic F A := (algebraicClosure.isAlgClosure F L).isAlgebraic
    exact (Algebra.IsAlgebraic.cardinalMk_le_max F A).trans_lt (max_lt h1 hκ)

variable {G : Type u} [Group G] {L : Type u} [Field L]

theorem exists_not_over (ι : G →* Matrix.SpecialLinearGroup (Fin 2) L)
    (hι : Function.Injective ι) (hG : ℵ₀ < #G) {K : Subfield L} (hK : #K < #G) :
    ∃ g, ¬ Over K (ι g) := by
  by_contra! h
  have hinj : Function.Injective fun (g : G) (p : Fin 2 × Fin 2) ↦ (⟨_, h g p.1 p.2⟩ : K) := by
    intro g g' hgg
    apply hι
    ext i j
    exact congrArg Subtype.val (congrFun hgg (i, j))
  have h1 := mk_le_of_injective hinj
  have h2 : #(Fin 2 × Fin 2 → K) ≤ max #K ℵ₀ := by
    simpa using power_nat_le_max (c := #K) (n := 4)
  exact absurd (h1.trans h2) (not_le.mpr (max_lt hK hG))

/-- Elements of a group of matrices whose entries lie in a subfield. -/
def overSubgroup (ι : G →* Matrix.SpecialLinearGroup (Fin 2) L) (K : Subfield L) : Subgroup G where
  carrier := {g | Over K (ι g)}
  mul_mem' h h' := by rw [Set.mem_ofPred_eq, map_mul]; exact h.mul h'
  one_mem' := by
    intro i j
    rw [map_one]
    fin_cases i <;> fin_cases j <;> simp
  inv_mem' h := by rw [Set.mem_ofPred_eq, map_inv]; exact h.inv

/-- Reduction of the matrices over a subfield of `V`. -/
noncomputable def reduce (ι : G →* Matrix.SpecialLinearGroup (Fin 2) L) {K : Subfield L}
    {V : ValuationSubring L} (hV : ∀ x ∈ K, x ∈ V) :
    overSubgroup ι K →* Matrix.SpecialLinearGroup (Fin 2) (ResidueField V) :=
  (Matrix.SpecialLinearGroup.map (residue V)).comp
    { toFun := fun g ↦ ⟨.of fun i j ↦ ⟨ι g i j, hV _ (g.2 i j)⟩, by
        apply Subtype.ext
        have := det_eq (ι g)
        rw [det_fin_two]
        exact this⟩
      map_one' := by
        ext i j
        change ι 1 i j = _
        rw [map_one]
        fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun g h ↦ by
        ext i j
        change ι (g * h) i j = _
        rw [map_mul]
        refine (congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul _ _) i) j).trans ?_
        refine .trans ?_ (congrArg Subtype.val
          (congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul _ _) i) j)).symm
        simp [Matrix.mul_apply, Fin.sum_univ_two] }

theorem reduce_apply (ι : G →* Matrix.SpecialLinearGroup (Fin 2) L) {K : Subfield L}
    {V : ValuationSubring L} (hV : ∀ x ∈ K, x ∈ V) (g : overSubgroup ι K) (i j : Fin 2) :
    reduce ι hV g i j = residue V ⟨ι g i j, hV _ (g.2 i j)⟩ := rfl

theorem red_reduce (ι : G →* Matrix.SpecialLinearGroup (Fin 2) L) {K : Subfield L}
    {V : ValuationSubring L} (hV : ∀ x ∈ K, x ∈ V) (g : overSubgroup ι K)
    {z : Fin 2 → ResidueField V} {v : Fin 2 → L} (h : Red V z v) :
    Red V (act (reduce ι hV g) z) (act (ι g) v) :=
  h.mulVec (M := .of fun i j ↦ ⟨ι g i j, hV _ (g.2 i j)⟩) one_ne_zero fun _ _ ↦ (one_mul _).symm

/-- Over a small non-metabelian-by-squares subgroup of an uncountable group of matrices there is a
free letter. -/
theorem exists_isFreeLetter [IsAlgClosed L] (ι : G →* Matrix.SpecialLinearGroup (Fin 2) L)
    (hι : Function.Injective ι) (hneg : ∀ g, ι g ≠ -1) (hG : ℵ₀ < #G) {P : Subgroup G}
    (hPG : #P < #G) (hlaw : ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, ∃ s ∈ P,
      ⁅⁅p ^ 2, q ^ 2⁆, ⁅r ^ 2, s ^ 2⁆⁆ ≠ 1) :
    ∃ b, IsFreeLetter P b := by
  classical
  -- three algebraically closed fields and three elements of `G`
  have hentries : ∀ (K : Subfield L), #K < #G → ∀ g : G, ∃ K' : Subfield L, K ≤ K' ∧
      IsAlgClosed K' ∧ #K' < #G ∧ Over K' (ι g) := by
    intro K hK g
    obtain ⟨K', h1, h2, h3⟩ := exists_isAlgClosed_subfield hG
      ((K : Set L) ∪ Set.range fun p : Fin 2 × Fin 2 ↦ ι g p.1 p.2)
      ((mk_union_le _ _).trans_lt (add_lt_of_lt hG.le hK
        ((lt_aleph0_of_finite _).trans hG)))
    exact ⟨K', fun x hx ↦ h1 (.inl hx), h2, h3, fun i j ↦ h1 (.inr ⟨(i, j), rfl⟩)⟩
  obtain ⟨K, hPK, _, hK⟩ := exists_isAlgClosed_subfield hG
    (Set.range fun p : P × Fin 2 × Fin 2 ↦ ι p.1 p.2.1 p.2.2) (by
      refine mk_range_le.trans_lt ?_
      rw [mk_prod]
      refine mul_lt_of_lt hG.le (by simpa using hPG) (.trans ?_ hG)
      exact lift_lt_aleph0.mpr (lt_aleph0_of_finite _))
  have hP : ∀ p ∈ P, Over K (ι p) := fun p hp i j ↦ hPK ⟨(⟨p, hp⟩, i, j), rfl⟩
  obtain ⟨g₁, hg₁⟩ := exists_not_over ι hι hG hK
  obtain ⟨K₁, hKK₁, _, hK₁, hg₁'⟩ := hentries K hK g₁
  obtain ⟨g₂, hg₂⟩ := exists_not_over ι hι hG hK₁
  obtain ⟨K₂, hK₁₂, _, hK₂, hg₂'⟩ := hentries K₁ hK₁ g₂
  obtain ⟨u, hu⟩ := exists_not_over ι hι hG hK₂
  -- a valuation ring that contains the largest field and not all entries of `u`
  obtain ⟨V, hV, i, j, huV⟩ : ∃ V : ValuationSubring L, (∀ x ∈ K₂, x ∈ V) ∧
      ∃ i j, ι u i j ∉ V := by
    unfold Over at hu
    push Not at hu
    obtain ⟨i, j, hij⟩ := hu
    have : IsIntegrallyClosedIn K₂.toSubring L := by
      refine Subring.isIntegrallyClosedIn_iff.mpr fun {x} hx ↦ ?_
      have hx' : IsIntegral K₂ x := hx
      exact mem_of_isRoot (F := K₂) (minpoly.ne_zero hx') (by
        rw [Polynomial.IsRoot, Polynomial.eval_map]; exact minpoly.aeval K₂ x)
    obtain ⟨V, hV, h⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := K₂.toSubring) (x := ι u i j) hij
    exact ⟨V, fun x hx ↦ hV hx, i, j, h⟩
  let Γ := overSubgroup ι K₂
  let τ := reduce ι hV
  have hK₂' : K ≤ K₂ := hKK₁.trans hK₁₂
  -- the images of the fields in the residue field
  let f : K₂ →+* ResidueField V := (residue V).comp
    { toFun := fun x ↦ ⟨x, hV x x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let bar (F : Subfield L) : Subfield (ResidueField V) := (F.comap K₂.subtype).map f
  have hbar_closed : ∀ F : Subfield L, F ≤ K₂ → IsAlgClosed F → IsAlgClosed (bar F) := by
    intro F hF _
    let e : F →+* bar F := (f.comp (Subfield.inclusion hF)).codRestrict (bar F)
      fun x ↦ ⟨⟨x, hF x.2⟩, x.2, rfl⟩
    refine IsAlgClosed.of_ringEquiv F _ (RingEquiv.ofBijective e ⟨e.injective, ?_⟩)
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hbar_over : ∀ (F : Subfield L) (g : Γ), Over (bar F) (τ g) ↔ Over F (ι g) := by
    intro F g
    refine forall₂_congr fun i j ↦ ?_
    constructor
    · rintro ⟨x, hx, hxg⟩
      have : x = ⟨ι g i j, g.2 i j⟩ := f.injective hxg
      rw [this] at hx
      exact hx
    · exact fun h ↦ ⟨⟨ι g i j, g.2 i j⟩, h, rfl⟩
  have := hbar_closed K hK₂' inferInstance
  have := hbar_closed K₁ hK₁₂ inferInstance
  have hτ : ∀ g : Γ, τ g = 1 ∨ τ g = -1 → g = 1 := by
    intro g hg
    have hent : ∀ i j, f ⟨ι g i j, g.2 i j⟩ = τ g i j := fun _ _ ↦ rfl
    apply Subtype.ext
    rcases hg with hg | hg
    · apply hι
      ext i j
      have h1 := hent i j
      rw [hg] at h1
      have h2 : f ⟨ι g i j, g.2 i j⟩ = f ((1 : Matrix (Fin 2) (Fin 2) K₂) i j) := by
        rw [h1]; fin_cases i <;> fin_cases j <;> simp
      have h3 := congrArg Subtype.val (f.injective h2)
      change ι g i j = _ at h3
      rw [h3]
      change _ = ι 1 i j
      rw [map_one]
      fin_cases i <;> fin_cases j <;> simp
    · refine absurd ?_ (hneg g)
      ext i j
      have h1 := hent i j
      rw [hg] at h1
      have h2 : f ⟨ι g i j, g.2 i j⟩ = f ((-1 : Matrix (Fin 2) (Fin 2) K₂) i j) := by
        rw [h1]; fin_cases i <;> fin_cases j <;> simp
      have h3 := congrArg Subtype.val (f.injective h2)
      change ι g i j = _ at h3
      rw [h3]
      fin_cases i <;> fin_cases j <;> simp
  let Q : Subgroup Γ := P.subgroupOf Γ
  have hPΓ : ∀ p ∈ P, p ∈ Γ := fun p hp i j ↦ hK₂' (hP p hp i j)
  have hmove : ∀ z ≠ 0, ∃ p ∈ Q, ¬ Par z (act (τ (p ^ 2)) z) := by
    intro z hz
    by_contra! hcon
    obtain ⟨p, hp, q, hq, r, hr, s, hs, hne⟩ := hlaw
    have h1 := commutator_commute hz (hcon ⟨p, hPΓ p hp⟩ hp) (hcon ⟨q, hPΓ q hq⟩ hq)
      (hcon ⟨r, hPΓ r hr⟩ hr) (hcon ⟨s, hPΓ s hs⟩ hs)
    rw [← map_commutatorElement, ← map_commutatorElement, ← map_commutatorElement] at h1
    exact hne (congrArg Subtype.val (hτ _ (.inl h1)))
  -- the element `u` acts through a singular matrix
  obtain ⟨t, M, ht, hM, hM0, hMdet⟩ := exists_scaling (ι u) huV
  obtain ⟨a, b, ha, hb, hab, hba⟩ := exists_image_kernel hM0 hMdet
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_separated τ (P := Q) (K := bar K) (K₁ := bar K₁)
    ((Subfield.gc_map_comap f).monotone_l ((Subfield.gc_map_comap _).monotone_u hKK₁)) (fun p hp ↦ (hbar_over K p).mpr (hP _ hp))
    hτ hmove (g₁ := ⟨g₁, fun i j ↦ hK₁₂ (hg₁' i j)⟩) (g₂ := ⟨g₂, hg₂'⟩)
    (fun h ↦ hg₁ ((hbar_over K _).mp h)) ((hbar_over K₁ _).mpr hg₁')
    (fun h ↦ hg₂ ((hbar_over K₁ _).mp h)) ha hb
  have hu_red : ∀ {z v}, Red V z v → ¬ Par b z → ∃ z', z' ≠ 0 ∧ Par a z' ∧
      Red V z' (act (ι u) v) := fun h h' ↦
    ⟨_, (hab _ h').1, (hab _ h').2, h.mulVec ht hM⟩
  have hu_red' : ∀ {z v}, Red V z v → ¬ Par a z → ∃ z', z' ≠ 0 ∧ Par b z' ∧
      Red V z' (act (ι u⁻¹) v) := by
    intro z v h h'
    refine ⟨_, (hba _ h').1, (hba _ h').2, ?_⟩
    have h1 : (M.map (residue V)).adjugate = M.adjugate.map (residue V) :=
      (RingHom.map_adjugate (residue V) M).symm
    rw [h1, map_inv]
    refine h.mulVec (s := t) ht fun i j ↦ ?_
    have h2 : (ι u)⁻¹ i j = adjugate (ι u : Matrix (Fin 2) (Fin 2) L) i j :=
      congrFun (congrFun (Matrix.SpecialLinearGroup.coe_inv _) i) j
    refine .trans ?_ (congrArg (t * ·) h2.symm)
    rw [adjugate_fin_two, adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [hM]
  let α := act (τ c) a
  let β := act (τ d) b
  have hα : α ≠ 0 := mulVec_ne_zero ha
  have hβ : β ≠ 0 := mulVec_ne_zero hb
  let D (γ : Fin 2 → ResidueField V) : Set (Fin 2 → L) := {v | ∃ z, z ≠ 0 ∧ Red V z v ∧ Par γ z}
  let N : Set (Fin 2 → L) := {v | v ≠ 0}
  have hDN : ∀ {γ}, D γ ⊆ N := by
    rintro γ v ⟨z, hz, ⟨e, he, w, hw, hwz⟩, -⟩ rfl
    apply hz
    ext i
    rw [← hwz, Pi.zero_apply, show w i = 0 from Subtype.ext (by rw [hw]; simp), map_zero]
  have hD : ∀ {γ z v}, z ≠ 0 → Red V z v → (v ∈ D γ ↔ Par γ z) := fun hz h ↦
    ⟨fun ⟨z', hz', h1, h2⟩ ↦ h2.trans hz' (h1.par h), fun h' ↦ ⟨_, hz, h, h'⟩⟩
  let act' : MulAction G (Fin 2 → L) :=
    { smul := fun g v ↦ act (ι g) v
      one_smul := fun v ↦ by change act (ι 1) v = v; rw [map_one, act_one]
      mul_smul := fun g h v ↦ by
        change act (ι (g * h)) v = act (ι g) (act (ι h) v)
        rw [map_mul, act_mul] }
  have hsmul : ∀ (g : G) (v : Fin 2 → L), g • v = act (ι g) v := fun _ _ ↦ rfl
  -- one step of the ping-pong game
  have hstep : ∀ (w : G) (c d : Γ) (a b : Fin 2 → ResidueField V),
      (∀ {z v}, Red V z v → ¬ Par b z → ∃ z', z' ≠ 0 ∧ Par a z' ∧ Red V z' (act (ι w) v)) →
      ∀ v ∈ N, v ∉ D (act (τ d) b) → ((c : G) * w * (d : G)⁻¹) • v ∈ D (act (τ c) a) := by
    intro w c d a b hw v hv hvD
    obtain ⟨z, hz, hzv⟩ := exists_red (V := V) hv
    rw [hD hz hzv] at hvD
    have h1 := red_reduce ι hV d⁻¹ hzv
    have h2 : ¬ Par b (act (τ d⁻¹) z) := by
      rw [← par_mulVec (g := τ d), ← act_mul, ← map_mul, mul_inv_cancel, map_one, act_one]
      exact hvD
    obtain ⟨z', hz', h3, h4⟩ := hw h1 h2
    refine ⟨_, mulVec_ne_zero hz', ?_, par_mulVec.mpr h3⟩
    rw [hsmul, map_mul, map_mul, act_mul, act_mul]
    exact red_reduce ι hV c h4
  refine ⟨c * u * (d : G)⁻¹, isFreeLetter_of_pingPong (N := N) (A := D α) (B := D β)
    (y := ![1, 0]) ?_ ?_ hDN hDN ?_ (hstep u c d a b hu_red) ?_⟩
  · have h1 : Red V ![1, 0] ![1, 0] := by
      refine ⟨1, one_ne_zero, ![1, 0], fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp
    have h0 : (![1, 0] : Fin 2 → ResidueField V) ≠ 0 := by simp
    have hrat : ∀ {γ}, ¬ IsRat (bar K) γ → ![1, 0] ∉ D γ := by
      intro γ hγ h
      exact hγ ⟨![1, 0], by simp [Fin.forall_fin_two, one_mem, zero_mem], h0, (hD h0 h1).mp h⟩
    refine ⟨by simp [N], ?_⟩
    rintro (h | h)
    · exact hrat hc h
    · exact hrat hd h
  · rw [Set.disjoint_left]
    rintro v ⟨z, hz, h1, h2⟩ h3
    rw [hD hz h1] at h3
    refine hcd 1 (one_mem _) ?_
    rw [map_one, act_one]
    exact h2.trans hz h3.symm
  · intro p hp hp1 v hv
    let p' : Γ := ⟨p, hPΓ p hp⟩
    have hfix : ∀ γ, γ ≠ 0 → ¬ IsRat (bar K) γ → ¬ Par γ (act (τ p') γ) := fun γ _ h h' ↦
      hp1 (congrArg Subtype.val
        (hτ p' (eq_one_or_neg_one ((hbar_over K p').mpr (hP p hp)) h h')))
    have hcd' : ¬ Par (act (τ p') β) α := by
      intro h
      refine hcd p'⁻¹ (inv_mem hp) ?_
      rw [← par_mulVec (g := τ p'), ← act_mul, ← map_mul, mul_inv_cancel, map_one, act_one]
      exact h.symm
    have hred : ∀ {z}, z ≠ 0 → Red V z v → ∀ {γ δ}, γ ≠ 0 → Par γ z →
        ¬ Par (act (τ p') γ) δ → p • v ∉ D δ := by
      intro z hz h1 γ δ hγ h2 h3 h4
      have h5 := (hD (mulVec_ne_zero hz) (red_reduce ι hV p' h1)).mp h4
      exact h3 ((par_mulVec.mpr h2).trans (mulVec_ne_zero hz) h5.symm)
    refine ⟨?_, ?_⟩
    · exact mulVec_ne_zero (hv.elim (fun h ↦ hDN h) fun h ↦ hDN h)
    rcases hv with ⟨z, hz, h1, h2⟩ | ⟨z, hz, h1, h2⟩
    · rintro (h | h)
      · exact hred hz h1 hα h2 (fun h ↦ hfix α hα hc h.symm) h
      · exact hred hz h1 hα h2 (hcd p' hp) h
    · rintro (h | h)
      · exact hred hz h1 hβ h2 hcd' h
      · exact hred hz h1 hβ h2 (fun h ↦ hfix β hβ hd h.symm) h
  · have := hstep u⁻¹ d c b a hu_red'
    have h : ((c : G) * u * (d : G)⁻¹)⁻¹ = d * u⁻¹ * (c : G)⁻¹ := by group
    rwa [← h] at this
