module

public import Frattini.FreeLetter
public import Frattini.Countable

/-! # Locally free groups are groups of matrices of size two -/

@[expose] public section

open Matrix IsLocalRing Subgroup Cardinal
open scoped Pointwise

universe u

/-- The hyperbolic matrix with eigenvalues `e`, `e⁻¹` and eigenlines `(1, y)`, `(1, y + 1)`. -/
noncomputable def hyp (e : ℂ) (he : e ≠ 0) (y : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![e * (1 + y) - e⁻¹ * y, -e + e⁻¹; (e - e⁻¹) * (y * (1 + y)), -e * y + e⁻¹ * (1 + y)], by
    rw [det_fin_two_of]; field_simp; ring⟩

/-- Free groups of finite rank embed in `SL₂(ℂ)`. -/
theorem exists_injective_freeGroup (n : ℕ) :
    ∃ ρ : FreeGroup (Fin (n + 2)) →* Matrix.SpecialLinearGroup (Fin 2) ℂ, Function.Injective ρ := by
  classical
  obtain ⟨K, -, _, hK⟩ := exists_isAlgClosed_subfield (L := ℂ) (κ := #ℂ)
    (by rw [Cardinal.mk_complex]; exact aleph0_lt_continuum) ∅ (by
      rw [Cardinal.mk_eq_zero, Cardinal.mk_complex]; exact aleph0_pos.trans aleph0_lt_continuum)
  obtain ⟨e, he⟩ : ∃ e : ℂ, e ∉ K := by
    by_contra! h
    exact hK.not_ge (mk_le_of_injective (f := fun x : ℂ ↦ (⟨x, h x⟩ : K))
      fun x y hxy ↦ congrArg Subtype.val hxy)
  have : IsIntegrallyClosedIn K.toSubring ℂ := by
    refine Subring.isIntegrallyClosedIn_iff.mpr fun {x} hx ↦ ?_
    have hx' : IsIntegral K x := hx
    exact mem_of_isRoot (F := K) (minpoly.ne_zero hx') (by
      rw [Polynomial.IsRoot, Polynomial.eval_map]; exact minpoly.aeval K x)
  obtain ⟨V, hV, heV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := K.toSubring) (x := e) he
  have he0 : e ≠ 0 := fun h ↦ heV (h ▸ zero_mem V)
  have hinv : e⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left heV
  let w : V := ⟨e⁻¹, hinv⟩
  have hw : residue V w = 0 := by
    rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_exists_inv]
    rintro ⟨x, hx⟩
    have h1 : e⁻¹ * (x : ℂ) = 1 := congrArg Subtype.val hx
    have h2 : (x : ℂ) = e := by field_simp at h1; exact h1
    exact heV (h2 ▸ x.2)
  have hchar : ∀ m n : ℕ, (m : ResidueField V) = n → m = n := by
    let f : K →+* ResidueField V := (residue V).comp (Subring.inclusion hV)
    intro m n h
    have : f m = f n := by rw [map_natCast, map_natCast, h]
    have h2 := congrArg Subtype.val (f.injective this)
    exact_mod_cast h2
  let y (a : Fin (n + 2)) : ℕ := 2 * (a : ℕ)
  have hy : ∀ a b, y a = y b → a = b := fun a b h ↦ Fin.ext (by simp only [y] at h; lia)
  let Ω := {v : Fin 2 → ℂ // v ≠ 0}
  let _ : MulAction (Matrix.SpecialLinearGroup (Fin 2) ℂ) Ω :=
    { smul := fun g v ↦ ⟨act g v.1, mulVec_ne_zero v.2⟩
      one_smul := fun v ↦ Subtype.ext (act_one v.1)
      mul_smul := fun g h v ↦ Subtype.ext (act_mul g h v.1) }
  let D (m : ℕ) : Set Ω := {v | ∃ z, z ≠ 0 ∧ Red V z v.1 ∧ Par ![1, (m : ResidueField V)] z}
  have hDne : ∀ m, (D m).Nonempty := by
    intro m
    have h0 : (![1, (m : ℂ)] : Fin 2 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    refine ⟨⟨_, h0⟩, ![1, (m : ResidueField V)], fun h ↦ one_ne_zero (congrFun h 0),
      ⟨1, one_ne_zero, ![1, (m : V)], fun i ↦ ?_, fun i ↦ ?_⟩, by simp [Par]⟩ <;>
    fin_cases i <;> simp
  have hDdisj : ∀ m n, m ≠ n → Disjoint (D m) (D n) := by
    intro m n hmn
    rw [Set.disjoint_left]
    rintro v ⟨z, hz, h1, h2⟩ ⟨z', hz', h1', h2'⟩
    have := (h2.trans hz (h1.par h1')).trans hz' h2'.symm
    simp only [Par, cons_val_zero, cons_val_one, one_mul, mul_one] at this
    exact hmn (hchar _ _ this).symm
  have hstep : ∀ (m m' : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
      (M : Matrix (Fin 2) (Fin 2) V), (∀ i j, (M i j : ℂ) = e⁻¹ * g i j) →
      (∀ z, M.map (residue V) *ᵥ z = (m' * z 0 - z 1) • ![1, (m : ResidueField V)] ∨
        M.map (residue V) *ᵥ z = -(m' * z 0 - z 1) • ![1, (m : ResidueField V)]) →
      g • (D m')ᶜ ⊆ D m := by
    rintro m m' g M hM hMz _ ⟨v, hv, rfl⟩
    obtain ⟨z, hz, hzv⟩ := exists_red (V := V) v.2
    have h1 : (m' * z 0 - z 1 : ResidueField V) ≠ 0 := fun h ↦ hv ⟨z, hz, hzv, by
      simp only [Par, cons_val_zero, cons_val_one]; linear_combination -h⟩
    have h2 : (![1, (m : ResidueField V)] : Fin 2 → _) ≠ 0 :=
      fun h ↦ one_ne_zero (congrFun h 0)
    have h3 := hzv.mulVec (inv_ne_zero he0) hM
    rcases hMz z with h | h
    · exact ⟨_, h ▸ smul_ne_zero h1 h2, h3, by rw [h]; simp [Par]; ring⟩
    · exact ⟨_, h ▸ smul_ne_zero (neg_ne_zero.mpr h1) h2, h3, by rw [h]; simp [Par]; ring⟩
  refine ⟨FreeGroup.lift fun a ↦ hyp e he0 (y a),
    FreeGroup.injective_lift_of_ping_pong (α := Ω) (fun a ↦ hyp e he0 (y a)) (fun a ↦ D (y a))
      (fun a ↦ D (y a + 1)) (fun a ↦ hDne _) (fun a b hab ↦ hDdisj _ _ fun h ↦ hab (hy _ _ h))
      (fun a b hab ↦ hDdisj _ _ fun h ↦ hab (hy _ _ (by lia)))
      (fun a b ↦ hDdisj _ _ (by simp only [y]; lia)) (fun a ↦ ?_) (fun a ↦ ?_)⟩
  · refine hstep _ _ _ !![(1 + y a) - w * w * y a, -1 + w * w;
      (1 - w * w) * (y a * (1 + y a)), -y a + w * w * (1 + y a)] (fun i j ↦ ?_) (fun z ↦ .inl ?_)
    · fin_cases i <;> fin_cases j <;> simp [hyp, w] <;> field_simp
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw] <;> ring
  · refine hstep _ _ _ !![-y a + w * w * (1 + y a), 1 - w * w;
      -((1 - w * w) * (y a * (1 + y a))), (1 + y a) - w * w * y a] (fun i j ↦ ?_)
      (fun z ↦ .inr ?_)
    · have h2 : (hyp e he0 (y a))⁻¹ i j =
          adjugate (hyp e he0 (y a) : Matrix (Fin 2) (Fin 2) ℂ) i j :=
        congrFun (congrFun (Matrix.SpecialLinearGroup.coe_inv _) i) j
      refine .trans ?_ (congrArg (e⁻¹ * ·) h2.symm)
      rw [adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> simp [hyp, w] <;> field_simp <;> ring
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw] <;> ring

variable {G : Type u} [Group G]

/-- A locally free group embeds in `SL₂` over an algebraically closed field. -/
theorem IsLocallyFreeGroup.exists_embedding (hG : IsLocallyFreeGroup G) :
    ∃ (L : Type u) (_ : Field L) (_ : IsAlgClosed L)
      (ι : G →* Matrix.SpecialLinearGroup (Fin 2) L), Function.Injective ι ∧ ∀ g, ι g ≠ -1 := by
  classical
  let φ : Ultrafilter (Finset G) := Ultrafilter.of Filter.atTop
  have hφ : ∀ s : Finset G, ∀ᶠ t in (φ : Filter (Finset G)), s ⊆ t := fun s ↦
    Ultrafilter.of_le Filter.atTop (Filter.eventually_ge_atTop s)
  have hfree : ∀ s : Finset G, ∃ ρ : closure (s : Set G) →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
      Function.Injective ρ := by
    intro s
    obtain ⟨α, _, i, hi, hr⟩ := hG.exists_freeGroup (F := closure (s : Set G))
      (isMulFG_iff.mpr ⟨s, rfl⟩)
    obtain ⟨n, ⟨j⟩⟩ := Finite.exists_equiv_fin α
    obtain ⟨ρ, hρ⟩ := exists_injective_freeGroup n
    let m := FreeGroup.map (fun x : α ↦ Fin.castAdd 2 (j x))
    have hm : Function.Injective m :=
      FreeGroup.map_injective ((Fin.castAdd_injective n 2).comp j.injective)
    let e := (MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr hr)
    exact ⟨(ρ.comp m).comp e.symm.toMonoidHom, (hρ.comp hm).comp e.symm.injective⟩
  choose ρ hρ using hfree
  let f (s : Finset G) (g : G) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    if h : g ∈ closure (s : Set G) then ρ s ⟨g, h⟩ else 1
  have hf : ∀ s : Finset G, ∀ g (hg : g ∈ closure (s : Set G)), f s g = ρ s ⟨g, hg⟩ :=
    fun s g hg ↦ by simp only [f, hg, dite_true]
  have hev : ∀ s : Finset G, ∀ᶠ t : Finset G in (φ : Filter (Finset G)), ∀ g ∈ s,
      g ∈ closure (t : Set G) := fun s ↦ (hφ s).mono fun t ht g hg ↦ subset_closure (ht hg)
  let F := Filter.Germ (φ : Filter (Finset G)) ℂ
  let c : ℂ →+* F :=
    { toFun := fun x ↦ (x : F)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let ent (g : G) (i j : Fin 2) : F := ((fun s ↦ f s g i j : Finset G → ℂ) : F)
  let ι₀ : G →* Matrix.SpecialLinearGroup (Fin 2) F :=
    { toFun := fun g ↦ ⟨.of (ent g), by
        rw [det_fin_two]
        refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun s ↦ ?_)
        exact det_eq (f s g)⟩
      map_one' := by
        ext i j
        have h1 : ent 1 i j = c ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
          refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun s ↦ ?_)
          have : f s 1 = 1 := by rw [hf s 1 (one_mem _)]; exact map_one _
          change f s 1 i j = _
          rw [this]; rfl
        refine h1.trans ?_
        fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun g h ↦ by
        ext i j
        refine .trans ?_ (congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul _ _) i) j).symm
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        refine Filter.Germ.coe_eq.mpr ((hev {g, h}).mono fun s hs ↦ ?_)
        have hg := hs g (by simp)
        have hh := hs h (by simp)
        have h1 : f s (g * h) = f s g * f s h := by
          rw [hf s _ (mul_mem hg hh), hf s g hg, hf s h hh, ← map_mul]; rfl
        change f s (g * h) i j = f s g i 0 * f s h 0 j + f s g i 1 * f s h 1 j
        rw [h1]
        refine (congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul _ _) i) j).trans ?_
        rw [Matrix.mul_apply, Fin.sum_univ_two] }
  have hι₀ : Function.Injective ι₀ := by
    intro g h hgh
    have h1 : ∀ i j, ∀ᶠ s in (φ : Filter (Finset G)), f s g i j = f s h i j := fun i j ↦
      Filter.Germ.coe_eq.mp
        (congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) F ↦ A i j) hgh)
    have h2 := Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr (h1 i)
    obtain ⟨s, hs1, hs2⟩ := (h2.and (hev {g, h})).exists
    have h3 : f s g = f s h := by ext i j; exact hs1 i j
    rw [hf s g (hs2 g (by simp)), hf s h (hs2 h (by simp))] at h3
    exact congrArg Subtype.val (hρ s h3)
  let L := AlgebraicClosure F
  let ι := (Matrix.SpecialLinearGroup.map (algebraMap F L)).comp ι₀
  have hι : Function.Injective ι := by
    intro g h hgh
    apply hι₀
    ext i j
    exact (algebraMap F L).injective
      (congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) L ↦ A i j) hgh)
  refine ⟨L, inferInstance, inferInstance, ι, hι, fun g hg ↦ ?_⟩
  have h1 : g ^ 2 = 1 := hι (by rw [map_pow, hg, map_one]; simp)
  have h2 : g = 1 := by
    obtain ⟨α, _, i, hi, hr⟩ := hG.exists_freeGroup (F := zpowers g)
      (isMulFG_iff.mpr ⟨{g}, by simp [zpowers_eq_closure]⟩)
    have hfin : Finite (zpowers g) :=
      finite_zpowers.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, h1⟩)
    have : Finite (FreeGroup α) := Finite.of_injective
      (fun x ↦ (⟨i x, hr ▸ ⟨x, rfl⟩⟩ : zpowers g)) fun u v h ↦ hi (congrArg Subtype.val h)
    obtain ⟨u, rfl⟩ : g ∈ i.range := hr ▸ mem_zpowers g
    rcases isEmpty_or_nonempty α with h | h
    · rw [Subsingleton.elim u 1, map_one]
    · exact (not_finite (FreeGroup α)).elim
  rw [h2, map_one] at hg
  have h3 : (1 : L) = -1 := by
    simpa using congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) L ↦ A 0 0) hg
  have h4 : ((algebraMap F L).comp c) 1 = ((algebraMap F L).comp c) (-1) := by
    rw [map_neg, map_one]; exact h3
  have h5 := ((algebraMap F L).comp c).injective h4
  norm_num at h5
