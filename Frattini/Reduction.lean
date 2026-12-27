module

public import Frattini.PingPong

/-! # Reduction of vectors and matrices modulo a valuation ring -/

@[expose] public section

open Matrix IsLocalRing

variable {L : Type*} [Field L] (V : ValuationSubring L)

/-- After scaling, the vector `v` has entries in `V` and reduces to `z`. -/
def Red (z : Fin 2 → ResidueField V) (v : Fin 2 → L) : Prop :=
  ∃ c : L, c ≠ 0 ∧ ∃ w : Fin 2 → V, (∀ i, (w i : L) = c * v i) ∧ ∀ i, residue V (w i) = z i

variable {V}

theorem exists_red {v : Fin 2 → L} (hv : v ≠ 0) : ∃ z, z ≠ 0 ∧ Red V z v := by
  have key : ∀ i j : Fin 2, i ≠ j → v i ≠ 0 → (v i)⁻¹ * v j ∈ V → ∃ z, z ≠ 0 ∧ Red V z v := by
    intro i j hij hi hj
    have hall : ∀ l, (v i)⁻¹ * v l ∈ V := by
      intro l
      obtain rfl | rfl : l = i ∨ l = j := by omega
      · rw [inv_mul_cancel₀ hi]; exact one_mem V
      · exact hj
    refine ⟨fun l ↦ residue V ⟨_, hall l⟩, fun h ↦ ?_, (v i)⁻¹, inv_ne_zero hi,
      fun l ↦ ⟨_, hall l⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h1 : residue V ⟨_, hall i⟩ = 0 := congrFun h i
    have h2 : (⟨_, hall i⟩ : V) = 1 := Subtype.ext (inv_mul_cancel₀ hi)
    rw [h2, map_one] at h1
    exact one_ne_zero h1
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> simp [h0, h1])
    exact key 1 0 (by decide) h1 (by rw [h0, mul_zero]; exact zero_mem V)
  · by_cases h1 : v 1 = 0
    · exact key 0 1 (by decide) h0 (by rw [h1, mul_zero]; exact zero_mem V)
    · rcases V.mem_or_inv_mem ((v 0)⁻¹ * v 1) with h | h
      · exact key 0 1 (by decide) h0 h
      · refine key 1 0 (by decide) h1 ?_
        rwa [mul_inv, inv_inv, mul_comm] at h

theorem Red.par {z z' : Fin 2 → ResidueField V} {v : Fin 2 → L} (h : Red V z v)
    (h' : Red V z' v) : Par z z' := by
  obtain ⟨c, -, w, hw, hwz⟩ := h
  obtain ⟨c', -, w', hw', hwz'⟩ := h'
  unfold Par
  rw [← hwz, ← hwz, ← hwz', ← hwz', ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  push_cast
  rw [hw, hw, hw', hw']
  ring

/-- A matrix that is integral after scaling acts on reductions through its residue. -/
theorem Red.mulVec {A : Matrix (Fin 2) (Fin 2) L} {M : Matrix (Fin 2) (Fin 2) V} {s : L}
    (hs : s ≠ 0) (hM : ∀ i j, (M i j : L) = s * A i j) {z : Fin 2 → ResidueField V}
    {v : Fin 2 → L} (h : Red V z v) : Red V (M.map (residue V) *ᵥ z) (A *ᵥ v) := by
  obtain ⟨c, hc, w, hw, hwz⟩ := h
  refine ⟨s * c, mul_ne_zero hs hc, M *ᵥ w, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    push_cast
    rw [hM, hM, hw, hw]; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul, hwz, map_apply]

/-- A singular nonzero matrix of size two sends lines off its kernel to its image, and the same
holds for its adjugate with the roles exchanged. -/
theorem exists_image_kernel {k : Type*} [Field k] {N : Matrix (Fin 2) (Fin 2) k} (hN : N ≠ 0)
    (hdet : N.det = 0) : ∃ a b : Fin 2 → k, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ z, ¬ Par b z → N *ᵥ z ≠ 0 ∧ Par a (N *ᵥ z)) ∧
      ∀ z, ¬ Par a z → N.adjugate *ᵥ z ≠ 0 ∧ Par b (N.adjugate *ᵥ z) := by
  rw [det_fin_two] at hdet
  have key : ∀ i j : Fin 2, N i j ≠ 0 → ∃ a b : Fin 2 → k, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ z, ¬ Par b z → N *ᵥ z ≠ 0 ∧ Par a (N *ᵥ z)) ∧
      ∀ z, ¬ Par a z → N.adjugate *ᵥ z ≠ 0 ∧ Par b (N.adjugate *ᵥ z) := by
    intro i j hij
    refine ⟨![N 0 j, N 1 j], ![-N i 1, N i 0], ?_, ?_, fun z hz ↦ ⟨fun h ↦ hz ?_, ?_⟩,
      fun z hz ↦ ⟨fun h ↦ hz ?_, ?_⟩⟩
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      fin_cases i <;> simp_all
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      fin_cases j <;> simp_all
    · have h1 := congrFun h i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h1
      simp only [Par, cons_val_zero, cons_val_one]
      linear_combination -h1
    · simp only [Par, Matrix.mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · linear_combination z 1 * hdet
      · linear_combination -z 0 * hdet
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      rw [adjugate_fin_two] at h0 h1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, of_apply,
        cons_val_zero, cons_val_one] at h0 h1
      simp only [Par, cons_val_zero, cons_val_one]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · linear_combination h1
      · linear_combination -h0
    · rw [adjugate_fin_two]
      simp only [Par, Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
        cons_val_one]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · linear_combination -z 0 * hdet
      · linear_combination -z 1 * hdet
  by_contra! hcon
  apply hN
  ext i j
  by_contra h
  obtain ⟨a, b, h1, h2, h3, h4⟩ := key i j h
  obtain ⟨z, h5, h6⟩ := hcon a b h1 h2 h3
  exact h6 (h4 z h5).1 (h4 z h5).2

/-- A matrix with an entry outside `V` is integral with singular nonzero residue after scaling. -/
theorem exists_scaling (g : Matrix.SpecialLinearGroup (Fin 2) L) {i j : Fin 2} (hg : g i j ∉ V) :
    ∃ (s : L) (M : Matrix (Fin 2) (Fin 2) V), s ≠ 0 ∧ (∀ i j, (M i j : L) = s * g i j) ∧
      M.map (residue V) ≠ 0 ∧ (M.map (residue V)).det = 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := Finite.exists_max fun p : Fin 2 × Fin 2 ↦ V.valuation (g p.1 p.2)
  have hV : g a b ∉ V := by
    rw [← V.valuation_le_one_iff] at hg ⊢
    exact fun h ↦ hg ((hab (i, j)).trans h)
  have h0 : g a b ≠ 0 := fun h ↦ hV (h ▸ zero_mem V)
  have hv0 : V.valuation (g a b) ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hmem : ∀ c d, (g a b)⁻¹ * g c d ∈ V := by
    intro c d
    rw [← V.valuation_le_one_iff, map_mul, map_inv₀]
    exact (inv_mul_le_one₀ (zero_lt_iff.mpr hv0)).mpr (hab (c, d))
  let M : Matrix (Fin 2) (Fin 2) V := fun c d ↦ ⟨_, hmem c d⟩
  have hinv : (g a b)⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left hV
  have hres : residue V ⟨_, hinv⟩ = 0 := by
    rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨w, hw⟩
    have h1 : ((w : V) : L) * ((w⁻¹ : Vˣ) : V) = 1 := by
      rw [← V.coe_mul, Units.mul_inv]; rfl
    rw [hw] at h1
    have h2 : (((w⁻¹ : Vˣ) : V) : L) = g a b := by
      change (g a b)⁻¹ * _ = 1 at h1
      field_simp at h1
      exact h1
    exact hV (h2 ▸ ((w⁻¹ : Vˣ) : V).2)
  refine ⟨(g a b)⁻¹, M, inv_ne_zero h0, fun _ _ ↦ rfl, fun h ↦ ?_, ?_⟩
  · have h1 : residue V (M a b) = 0 := congrFun (congrFun h a) b
    have h2 : M a b = 1 := Subtype.ext (inv_mul_cancel₀ h0)
    rw [h2, map_one] at h1
    exact one_ne_zero h1
  · have h1 : M.det = ⟨_, hinv⟩ * ⟨_, hinv⟩ := by
      apply Subtype.ext
      have := det_eq g
      rw [det_fin_two]
      change (g a b)⁻¹ * g 0 0 * ((g a b)⁻¹ * g 1 1) - (g a b)⁻¹ * g 0 1 * ((g a b)⁻¹ * g 1 0) =
        (g a b)⁻¹ * (g a b)⁻¹
      linear_combination ((g a b)⁻¹ * (g a b)⁻¹) * this
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h1, map_mul, hres, mul_zero]
