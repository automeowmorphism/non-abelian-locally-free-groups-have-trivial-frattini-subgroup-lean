module

public import Mathlib

/-! # Directions in a plane that a matrix group moves away from a subfield -/

@[expose] public section

open Matrix
open scoped commutatorElement

variable {k : Type*} [Field k]

/-- Two vectors in the plane are parallel. -/
def Par (z w : Fin 2 → k) : Prop := z 0 * w 1 = z 1 * w 0

/-- The line of `z` is defined over the subfield `F`. -/
def IsRat (F : Subfield k) (z : Fin 2 → k) : Prop :=
  ∃ w : Fin 2 → k, (∀ i, w i ∈ F) ∧ w ≠ 0 ∧ Par z w

/-- The matrix has entries in the subfield `F`. -/
def Over (F : Subfield k) (g : Matrix.SpecialLinearGroup (Fin 2) k) : Prop := ∀ i j, g i j ∈ F

theorem ne_zero_iff {z : Fin 2 → k} : z ≠ 0 ↔ z 0 ≠ 0 ∨ z 1 ≠ 0 := by
  rw [Ne, funext_iff, Fin.forall_fin_two]; simp only [Pi.zero_apply]; tauto

theorem Par.symm {z w : Fin 2 → k} (h : Par z w) : Par w z := by
  unfold Par at *; linear_combination -h

theorem Par.trans {z w v : Fin 2 → k} (hw : w ≠ 0) (h : Par z w) (h' : Par w v) : Par z v := by
  unfold Par at *
  rcases ne_zero_iff.mp hw with h0 | h0 <;> apply mul_left_cancel₀ h0
  · linear_combination v 0 * h + z 0 * h'
  · linear_combination v 1 * h + z 1 * h'

theorem det_eq (g : Matrix.SpecialLinearGroup (Fin 2) k) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← det_fin_two]; exact g.det_coe

/-- The action on column vectors. -/
def act (g : Matrix.SpecialLinearGroup (Fin 2) k) (z : Fin 2 → k) : Fin 2 → k :=
  (g : Matrix (Fin 2) (Fin 2) k) *ᵥ z

theorem act_apply (g : Matrix.SpecialLinearGroup (Fin 2) k) (z : Fin 2 → k) (i : Fin 2) :
    act g z i = g i 0 * z 0 + g i 1 * z 1 := by
  simp [act, mulVec, dotProduct, Fin.sum_univ_two]

theorem act_mul (g h : Matrix.SpecialLinearGroup (Fin 2) k) (z : Fin 2 → k) :
    act (g * h) z = act g (act h z) := by
  simp only [act, mulVec_mulVec]; rfl

theorem act_one (z : Fin 2 → k) : act 1 z = z := by simp [act]

theorem act_inv_act (g : Matrix.SpecialLinearGroup (Fin 2) k) (z : Fin 2 → k) :
    act g⁻¹ (act g z) = z := by rw [← act_mul, inv_mul_cancel, act_one]

theorem act_smul (g : Matrix.SpecialLinearGroup (Fin 2) k) (c : k) (z : Fin 2 → k) :
    act g (c • z) = c • act g z := by simp [act, mulVec_smul]

theorem par_mulVec {g : Matrix.SpecialLinearGroup (Fin 2) k} {z w : Fin 2 → k} :
    Par (act g z) (act g w) ↔ Par z w := by
  have := det_eq g
  simp only [Par, act_apply]
  constructor <;> intro h
  · linear_combination h - (z 0 * w 1 - z 1 * w 0) * this
  · linear_combination h + (z 0 * w 1 - z 1 * w 0) * this

theorem mulVec_ne_zero {g : Matrix.SpecialLinearGroup (Fin 2) k} {z : Fin 2 → k} (hz : z ≠ 0) :
    act g z ≠ 0 := by
  intro h
  apply hz
  rw [← act_inv_act g z, h]; simp [act]

theorem IsRat.mulVec {F : Subfield k} {g : Matrix.SpecialLinearGroup (Fin 2) k} (hg : Over F g)
    {z : Fin 2 → k} (hz : IsRat F z) : IsRat F (act g z) := by
  obtain ⟨w, hw, hw0, h⟩ := hz
  refine ⟨act g w, fun i ↦ ?_, mulVec_ne_zero hw0, par_mulVec.mpr h⟩
  rw [act_apply]
  exact add_mem (mul_mem (hg _ _) (hw _)) (mul_mem (hg _ _) (hw _))

theorem IsRat.of_par {F : Subfield k} {z w : Fin 2 → k} (hz : z ≠ 0) (h : Par w z)
    (h' : IsRat F z) : IsRat F w := by
  obtain ⟨v, hv, hv0, h1⟩ := h'
  exact ⟨v, hv, hv0, h.trans hz h1⟩

theorem IsRat.mono {F F' : Subfield k} (h : F ≤ F') {z : Fin 2 → k} (hz : IsRat F z) :
    IsRat F' z :=
  let ⟨w, hw, h0, h1⟩ := hz; ⟨w, fun i ↦ h (hw i), h0, h1⟩

theorem Over.inv {F : Subfield k} {g : Matrix.SpecialLinearGroup (Fin 2) k} (hg : Over F g) :
    Over F g⁻¹ := by
  intro i j
  have h : g⁻¹ i j = adjugate (g : Matrix (Fin 2) (Fin 2) k) i j :=
    congrFun (congrFun (Matrix.SpecialLinearGroup.coe_inv g) i) j
  rw [h, adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [hg 0 0, hg 0 1, hg 1 0, hg 1 1]

theorem Over.mul {F : Subfield k} {g h : Matrix.SpecialLinearGroup (Fin 2) k} (hg : Over F g)
    (hh : Over F h) : Over F (g * h) := by
  intro i j
  have h : (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
    refine (congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul g h) i) j).trans ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h]
  exact add_mem (mul_mem (hg _ _) (hh _ _)) (mul_mem (hg _ _) (hh _ _))

theorem mem_of_isRoot {F : Subfield k} [IsAlgClosed F] {p : Polynomial F} (hp : p ≠ 0) {x : k}
    (h : (p.map F.subtype).IsRoot x) : x ∈ F := by
  have hx : x ∈ (p.map F.subtype).roots :=
    (Polynomial.mem_roots ((Polynomial.map_ne_zero_iff F.subtype_injective).mpr hp)).mpr h
  rw [(IsAlgClosed.splits p).roots_map, Multiset.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact y.2

theorem mem_of_sq_add {F : Subfield k} [IsAlgClosed F] {x b c : k} (hb : b ∈ F) (hc : c ∈ F)
    (h : x ^ 2 + b * x + c = 0) : x ∈ F := by
  let p : Polynomial F := .X ^ 2 + .C ⟨b, hb⟩ * .X + .C ⟨c, hc⟩
  have hp : p.Monic := by unfold p; monicity!
  exact mem_of_isRoot hp.ne_zero (by simpa [p, Polynomial.IsRoot] using h)

/-- A matrix over an algebraically closed `F` that fixes a line not defined over `F` is scalar. -/
theorem eq_one_or_neg_one {F : Subfield k} [IsAlgClosed F] {g : Matrix.SpecialLinearGroup (Fin 2) k}
    (hg : Over F g) {z : Fin 2 → k} (hzF : ¬ IsRat F z) (h : Par z (act g z)) :
    g = 1 ∨ g = -1 := by
  have hdet := det_eq g
  simp only [Par, act_apply] at h
  -- the line is a root of a quadratic form over `F`
  have h1 : z 1 ≠ 0 := by
    intro h1
    exact hzF ⟨![1, 0], by simp [Fin.forall_fin_two], by simp, by simp [Par, h1]⟩
  set x := z 0 / z 1 with hx
  have hx' : z 0 = x * z 1 := by rw [hx, div_mul_cancel₀ _ h1]
  have hxF : x ∉ F := fun hxF ↦ hzF ⟨![x, 1], by simp [Fin.forall_fin_two, hxF],
    by simp, by simp [Par, hx', mul_comm]⟩
  have hq : g 1 0 * x ^ 2 + (g 1 1 - g 0 0) * x - g 0 1 = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h1)
    rw [hx'] at h
    linear_combination h
  have hc : g 1 0 = 0 := by
    by_contra hc
    refine hxF (mem_of_sq_add (b := (g 1 1 - g 0 0) / g 1 0) (c := - g 0 1 / g 1 0)
      (div_mem (sub_mem (hg _ _) (hg _ _)) (hg _ _)) (div_mem (neg_mem (hg _ _)) (hg _ _)) ?_)
    field_simp
    linear_combination hq
  have ha : g 1 1 = g 0 0 := by
    by_contra ha
    have ha' := sub_ne_zero.mpr ha
    apply hxF
    have : x = g 0 1 / (g 1 1 - g 0 0) := by
      field_simp; linear_combination hq - x ^ 2 * hc
    rw [this]
    exact div_mem (hg _ _) (sub_mem (hg _ _) (hg _ _))
  have hb : g 0 1 = 0 := by linear_combination - hq + x ^ 2 * hc + x * ha
  have hs : g 0 0 = 1 ∨ g 0 0 = -1 := by
    rw [← mul_self_eq_one_iff]
    rw [ha, hb] at hdet
    linear_combination hdet
  rcases hs with hs | hs
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [hs, ha, hb, hc]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [hs, ha, hb, hc]

theorem unipotent_form {g : Matrix.SpecialLinearGroup (Fin 2) k} {z : Fin 2 → k} (hz : z ≠ 0)
    (h : act g z = z) : ∃ c : k, (g : Matrix (Fin 2) (Fin 2) k) = !![1 - c * z 0 * z 1, c * z 0 ^ 2;
      - c * z 1 ^ 2, 1 + c * z 0 * z 1] := by
  have hdet := det_eq g
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rw [act_apply] at h0 h1
  rcases ne_zero_iff.mp hz with hz0 | hz1
  · refine ⟨g 0 1 / z 0 ^ 2, ?_⟩
    have e1 : g 0 0 = 1 - g 0 1 * z 1 / z 0 := by field_simp; linear_combination h0
    have e2 : g 1 0 = z 1 / z 0 - g 1 1 * z 1 / z 0 := by
      field_simp; linear_combination h1
    have e3 : g 1 1 = 1 + g 0 1 * z 1 / z 0 := by
      rw [e1, e2] at hdet; field_simp at hdet ⊢; linear_combination hdet
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e1, e2, e3] <;> field_simp <;> ring
  · refine ⟨- g 1 0 / z 1 ^ 2, ?_⟩
    have e1 : g 1 1 = 1 - g 1 0 * z 0 / z 1 := by field_simp; linear_combination h1
    have e2 : g 0 1 = z 0 / z 1 - g 0 0 * z 0 / z 1 := by
      field_simp; linear_combination h0
    have e3 : g 0 0 = 1 + g 1 0 * z 0 / z 1 := by
      rw [e1, e2] at hdet; field_simp at hdet ⊢; linear_combination hdet
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e1, e2, e3] <;> field_simp <;> ring

theorem Par.exists_smul {z w : Fin 2 → k} (hz : z ≠ 0) (hw : w ≠ 0) (h : Par z w) :
    ∃ c : k, c ≠ 0 ∧ w = c • z := by
  have h' : ∃ c : k, w = c • z := by
    unfold Par at h
    rcases ne_zero_iff.mp hz with h0 | h0
    · refine ⟨w 0 / z 0, ?_⟩
      ext i; fin_cases i
      · simp [h0]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        field_simp; linear_combination h
    · refine ⟨w 1 / z 1, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        field_simp; linear_combination -h
      · simp [h0]
  obtain ⟨c, rfl⟩ := h'
  exact ⟨c, fun hc ↦ hw (by simp [hc]), rfl⟩

/-- Commutators of matrices that fix the line of `z` commute. -/
theorem commutator_commute {p q r s : Matrix.SpecialLinearGroup (Fin 2) k} {z : Fin 2 → k}
    (hz : z ≠ 0) (hp : Par z (act p z)) (hq : Par z (act q z)) (hr : Par z (act r z))
    (hs : Par z (act s z)) : ⁅⁅p, q⁆, ⁅r, s⁆⁆ = 1 := by
  have key : ∀ {g : Matrix.SpecialLinearGroup (Fin 2) k}, Par z (act g z) →
      ∃ c : k, c ≠ 0 ∧ act g z = c • z := fun hg ↦ hg.exists_smul hz (mulVec_ne_zero hz)
  have hinv : ∀ {g : Matrix.SpecialLinearGroup (Fin 2) k} {c : k}, c ≠ 0 → act g z = c • z →
      act g⁻¹ z = c⁻¹ • z := by
    intro g c hc h
    have := act_inv_act g z
    rw [h, act_smul] at this
    exact (eq_inv_smul_iff₀ hc).mpr this
  have hcomm : ∀ {g h : Matrix.SpecialLinearGroup (Fin 2) k}, Par z (act g z) → Par z (h.1 *ᵥ z) →
      act ⁅g, h⁆ z = z := by
    intro g h hg hh
    obtain ⟨c, hc, h1⟩ := key hg
    obtain ⟨d, hd, h2⟩ := key hh
    rw [commutatorElement_def]
    simp only [act_mul, hinv hc h1, hinv hd h2, act_smul,
      h1, h2, smul_smul]
    field_simp
    simp
  obtain ⟨c, hc⟩ := unipotent_form hz (hcomm hp hq)
  obtain ⟨d, hd⟩ := unipotent_form hz (hcomm hr hs)
  rw [commutatorElement_eq_one_iff_mul_comm]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  refine (congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul _ _) i) j).trans
    (.trans ?_ (congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul _ _) i) j).symm)
  rw [hc, hd]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- A matrix that takes three lines over `F` to lines over `F` has entries in `F`. -/
theorem over_of_three {F : Subfield k} [IsAlgClosed F] {g : Matrix.SpecialLinearGroup (Fin 2) k}
    {z : Fin 3 → Fin 2 → k} (h : ∀ i, IsRat F (z i)) (hz : ∀ i j, i ≠ j → ¬ Par (z i) (z j))
    (hg : ∀ i, IsRat F (act g (z i))) : Over F g := by
  have hz0 : ∀ i, z i ≠ 0 := by
    intro i hi
    obtain ⟨j, hj⟩ : ∃ j, i ≠ j :=
      (by decide : ∀ i : Fin 3, ∃ j, i ≠ j) i
    exact hz i j hj (by simp [Par, hi])
  choose w hw hw0 hzw using h
  choose v hv hv0 hgv using hg
  have hw' : ∀ i j, i ≠ j → ¬ Par (w i) (w j) := fun i j hij hp ↦
    hz i j hij (((hzw i).trans (hw0 i) hp).trans (hw0 j) (hzw j).symm)
  have h1 : ∀ i, ∃ c : k, c ≠ 0 ∧ act g (w i) = c • v i := fun i ↦
    Par.exists_smul (hv0 i) (mulVec_ne_zero (hw0 i))
      ((hgv i).symm.trans (mulVec_ne_zero (hz0 i)) (par_mulVec.mpr (hzw i)))
  choose c hc hcv using h1
  have hdet := det_eq g
  have hprod : ∀ i j, i ≠ j → c i * c j ∈ F := by
    intro i j hij
    have e : c i * c j * (v i 0 * v j 1 - v i 1 * v j 0) = w i 0 * w j 1 - w i 1 * w j 0 := by
      have a0 := congrFun (hcv i) 0
      have a1 := congrFun (hcv i) 1
      have b0 := congrFun (hcv j) 0
      have b1 := congrFun (hcv j) 1
      simp only [act_apply, Pi.smul_apply, smul_eq_mul] at a0 a1 b0 b1
      calc _ = (c i * v i 0) * (c j * v j 1) - (c i * v i 1) * (c j * v j 0) := by ring
        _ = _ := by
          rw [← a0, ← a1, ← b0, ← b1]
          linear_combination (w i 0 * w j 1 - w i 1 * w j 0) * hdet
    have hne : v i 0 * v j 1 - v i 1 * v j 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at e
      exact hw' i j hij (sub_eq_zero.mp e.symm)
    rw [← eq_div_iff hne] at e
    rw [e]
    exact div_mem (sub_mem (mul_mem (hw _ _) (hw _ _)) (mul_mem (hw _ _) (hw _ _)))
      (sub_mem (mul_mem (hv _ _) (hv _ _)) (mul_mem (hv _ _) (hv _ _)))
  have hcF : ∀ i, c i ∈ F := by
    intro i
    obtain ⟨j, l, hij, hil, hjl⟩ : ∃ j l, i ≠ j ∧ i ≠ l ∧ j ≠ l :=
      (by decide : ∀ i : Fin 3, ∃ j l, i ≠ j ∧ i ≠ l ∧ j ≠ l) i
    have : c i ^ 2 = (c i * c j) * (c i * c l) / (c j * c l) := by
      have := hc j
      have := hc l
      field_simp
    refine mem_of_sq_add (b := 0) (c := - c i ^ 2) (zero_mem _) (neg_mem ?_) (by ring)
    rw [this]
    exact div_mem (mul_mem (hprod _ _ hij) (hprod _ _ hil)) (hprod _ _ hjl)
  have hgw : ∀ i j, act g (w i) j ∈ F := fun i j ↦ by
    rw [hcv]; exact mul_mem (hcF i) (hv _ _)
  have hne : w 0 0 * w 1 1 - w 0 1 * w 1 0 ≠ 0 := fun h0 ↦
    hw' 0 1 (by decide) (sub_eq_zero.mp h0)
  have hΔ : w 0 0 * w 1 1 - w 0 1 * w 1 0 ∈ F :=
    sub_mem (mul_mem (hw _ _) (hw _ _)) (mul_mem (hw _ _) (hw _ _))
  intro i j
  have e0 := act_apply g (w 0) i
  have e1 := act_apply g (w 1) i
  fin_cases j
  · have : g i 0 = (act g (w 0) i * w 1 1 - act g (w 1) i * w 0 1) /
        (w 0 0 * w 1 1 - w 0 1 * w 1 0) := by
      rw [eq_div_iff hne, e0, e1]; ring
    change g i 0 ∈ F
    rw [this]
    exact div_mem (sub_mem (mul_mem (hgw _ _) (hw _ _)) (mul_mem (hgw _ _) (hw _ _))) hΔ
  · have : g i 1 = (act g (w 1) i * w 0 0 - act g (w 0) i * w 1 0) /
        (w 0 0 * w 1 1 - w 0 1 * w 1 0) := by
      rw [eq_div_iff hne, e0, e1]; ring
    change g i 1 ∈ F
    rw [this]
    exact div_mem (sub_mem (mul_mem (hgw _ _) (hw _ _)) (mul_mem (hgw _ _) (hw _ _))) hΔ

section Choice

variable {Γ : Type*} [Group Γ] (τ : Γ →* Matrix.SpecialLinearGroup (Fin 2) k) {P : Subgroup Γ}

theorem exists_not_rat {F : Subfield k} [IsAlgClosed F] (hP : ∀ p ∈ P, Over F (τ p))
    {z : Fin 2 → k} (hmove : ∃ p ∈ P, ¬ Par z (act (τ (p ^ 2)) z)) (hz : IsRat F z)
    {d : Γ} (hd : ¬ Over F (τ d)) : ∃ p ∈ P, ¬ IsRat F (act (τ (d * p)) z) := by
  by_contra! hcon
  obtain ⟨p, hp, hpz⟩ := hmove
  have hz0 : z ≠ 0 := by rintro rfl; exact hpz (by simp [Par])
  have e2 : act (τ (p ^ 2)) z = act (τ p) (act (τ p) z) := by rw [pow_two, map_mul, act_mul]
  have h01 : ¬ Par z (act (τ p) z) := fun h ↦ hpz (by
    rw [e2]; exact h.trans (mulVec_ne_zero hz0) (par_mulVec.mpr h))
  have h12 : ¬ Par (act (τ p) z) (act (τ (p ^ 2)) z) := fun h ↦
    h01 (par_mulVec.mp (e2 ▸ h))
  refine hd (over_of_three (z := ![z, act (τ p) z, act (τ (p ^ 2)) z]) ?_ ?_ ?_)
  · intro i
    fin_cases i
    · exact hz
    · exact hz.mulVec (hP p hp)
    · exact hz.mulVec (hP _ (pow_mem hp 2))
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact hpz
    · exact fun h ↦ h01 h.symm
    · exact absurd rfl hij
    · exact h12
    · exact fun h ↦ hpz h.symm
    · exact fun h ↦ h12 h.symm
    · exact absurd rfl hij
  · intro i
    fin_cases i
    · simpa using hcon 1 (one_mem _)
    · have := hcon p hp
      rwa [map_mul, act_mul] at this
    · have := hcon _ (pow_mem hp 2)
      rwa [map_mul, act_mul] at this

/-- Two lines can be moved so that neither is defined over `K` and `P` never takes one to the
other. -/
theorem exists_separated {K K₁ : Subfield k} [IsAlgClosed K] [IsAlgClosed K₁] (hK : K ≤ K₁)
    (hP : ∀ p ∈ P, Over K (τ p)) (hτ : ∀ g, τ g = 1 ∨ τ g = -1 → g = 1)
    (hmove : ∀ z ≠ 0, ∃ p ∈ P, ¬ Par z (act (τ (p ^ 2)) z)) {g₁ g₂ : Γ}
    (h₁ : ¬ Over K (τ g₁)) (h₁' : Over K₁ (τ g₁)) (h₂ : ¬ Over K₁ (τ g₂))
    {a b : Fin 2 → k} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c d : Γ, ¬ IsRat K (act (τ c) a) ∧ ¬ IsRat K (act (τ d) b) ∧
      ∀ p ∈ P, ¬ Par (act (τ p) (act (τ c) a)) (act (τ d) b) := by
  have hP₁ : ∀ p ∈ P, Over K₁ (τ p) := fun p hp i j ↦ hK (hP p hp i j)
  have key : ∀ {a b : Fin 2 → k}, a ≠ 0 → b ≠ 0 → IsRat K₁ a → ∃ c d : Γ,
      ¬ IsRat K (act (τ c) a) ∧ ¬ IsRat K (act (τ d) b) ∧
        ∀ p ∈ P, ¬ Par (act (τ p) (act (τ c) a)) (act (τ d) b) := by
    intro a b ha hb haK
    obtain ⟨c, hc, hc'⟩ : ∃ c, ¬ IsRat K (act (τ c) a) ∧ IsRat K₁ (act (τ c) a) := by
      by_cases h : IsRat K a
      · obtain ⟨p, hp, h'⟩ := exists_not_rat τ hP (hmove a ha) h h₁
        refine ⟨_, h', ?_⟩
        rw [map_mul]
        exact haK.mulVec (h₁'.mul (hP₁ p hp))
      · exact ⟨1, by rwa [map_one, act_one], by rwa [map_one, act_one]⟩
    obtain ⟨d, hd⟩ : ∃ d, ¬ IsRat K₁ (act (τ d) b) := by
      by_cases h : IsRat K₁ b
      · obtain ⟨p, -, h'⟩ := exists_not_rat τ hP₁ (hmove b hb) h h₂
        exact ⟨_, h'⟩
      · exact ⟨1, by rwa [map_one, act_one]⟩
    exact ⟨c, d, hc, fun h ↦ hd (h.mono hK), fun p hp h ↦
      hd ((hc'.mulVec (hP₁ p hp)).of_par (mulVec_ne_zero (mulVec_ne_zero ha)) h.symm)⟩
  by_cases haK : IsRat K₁ a
  · exact key ha hb haK
  by_cases hbK : IsRat K₁ b
  · obtain ⟨c, d, h1, h2, h3⟩ := key hb ha hbK
    refine ⟨d, c, h2, h1, fun p hp h ↦ h3 p⁻¹ (inv_mem hp) ?_⟩
    rw [← par_mulVec (g := τ p), ← act_mul, ← map_mul, mul_inv_cancel, map_one, act_one]
    exact h.symm
  by_cases hab : ∃ p ∈ P, Par (act (τ p) a) b
  · obtain ⟨q, hq, hqb⟩ := hab
    refine ⟨1, g₁, ?_, fun h ↦ hbK ?_, fun p hp h ↦ ?_⟩
    · rw [map_one, act_one]; exact fun h ↦ haK (h.mono hK)
    · have := (h.mono hK).mulVec h₁'.inv
      rwa [act_inv_act] at this
    · rw [map_one, act_one] at h
      have h4 : Par (act (τ p) a) (act (τ (g₁ * q)) a) := by
        rw [map_mul, act_mul]
        exact h.trans (mulVec_ne_zero hb) (par_mulVec.mpr hqb.symm)
      have h5 : Par a (act (τ (p⁻¹ * (g₁ * q))) a) := by
        rw [← par_mulVec (g := τ p), ← act_mul, ← map_mul, mul_inv_cancel_left]
        exact h4
      have h6 : Over K₁ (τ (p⁻¹ * (g₁ * q))) := by
        rw [map_mul, map_mul]
        exact (hP₁ _ (inv_mem hp)).mul (h₁'.mul (hP₁ q hq))
      have h7 := hτ _ (eq_one_or_neg_one h6 haK h5)
      apply h₁
      have : g₁ = p * q⁻¹ := by
        rw [inv_mul_eq_one] at h7; rw [h7]; group
      rw [this]
      exact hP _ (mul_mem hp (inv_mem hq))
  · push Not at hab
    refine ⟨1, 1, ?_, ?_, ?_⟩ <;> rw [map_one, act_one]
    · exact fun h ↦ haK (h.mono hK)
    · exact fun h ↦ hbK (h.mono hK)
    · rw [act_one]; exact hab

end Choice
