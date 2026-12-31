import ClockRows

/-! The input is the pair of compensated mild equations on the same D.
The initial terms and the spatial orientation are fixed by the common source. -/
noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {S : Strip} {K T ξ γ : ℝ} {A : Set ℝ}
    {f g : ℝ≥0 → Ω → ℝ → ℝ} {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ} {η : ℝ}
    {X Y B G : ℝ × Ω × ℝ → ℝ} {hK : 0 < K}

def bindRow (k : ℝ → ℝ → ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (B : ℝ × Ω × ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  k s y p * B (s,ω,y)

def GridRow (D : Stable.MarkedPRM a P F) (S : Strip) (hK : 0 < K)
    (μ : Measure ℝ) (n : ℕ) (T : ℝ) (X G : ℝ × Ω × ℝ → ℝ) : Prop :=
  ∀ᵐ p ∂volume, p ∈ slab T →
    Read D S hK (fun ω => row X p ω - startValue n μ p.1 p.2)
      (bindRow (gridImpulse n T) p G)

def FreeRow (D : Stable.MarkedPRM a P F) (S : Strip) (hK : 0 < K)
    (μ : Measure ℝ) (T : ℝ) (Y B : ℝ × Ω × ℝ → ℝ) : Prop :=
  ∀ᵐ p ∂volume, p ∈ slab T →
    Read D S hK (fun ω => row Y p ω - lineStart μ p)
      (bindRow (freeImpulse T) p B)

omit m in
theorem confines_sub (hx : confined T X) (hy : confined T Y) : confined T (X-Y) := by
  intro z hz
  simp [hx z hz, hy z hz]

def multiplier (a : Stable.Index) (K : ℝ) (S : Strip) := max 1 (variance a K S)

theorem multiplier_pos (a : Stable.Index) (K : ℝ) (S : Strip) : 0 < multiplier a K S :=
  zero_lt_one.trans_le (le_max_left _ _)

omit [IsProbabilityMeasure P] in
theorem kernel_row {p : ℝ × ℝ} (hb : confined T B) (hg : confined T G)
    (hi : MemLp (noiseErr n T Prod.fst (fun z => z.2.2) B p) 2 (planeNoise P))
    (hj : Integrable (fun z => (gridImpulse n T z.1 z.2.2 p * (G-B) z)^2) (planeNoise P))
    [SFinite P] :
    (∫ z, (plain (bindRow (gridImpulse n T) p G) z -
      plain (bindRow (freeImpulse T) p B) z)^2 ∂baseMeasure P) ≤
      2 * (∫ z, noiseErr n T Prod.fst (fun z => z.2.2) B p z ^ 2 ∂planeNoise P) +
      2 * feed P n T (G-B) p := by
  let J := fun z : ℝ × Ω × ℝ =>
    (gridImpulse n T z.1 z.2.2 p * G z - freeImpulse T z.1 z.2.2 p * B z)^2
  have hz (z : ℝ × Ω × ℝ) (h : z.1 < 0) : J z = 0 := by
    have ht : z.1 ∉ Set.Ioo 0 T := fun h' => (not_lt.mpr h.le) h'.1
    simp [J, hb z ht, hg z ht]
  refine le_trans (le_of_eq (base_integral (P := P) J hz)) ?_
  unfold feed
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    (hi.integrable_sq.const_mul 2) (hj.const_mul 2)]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
    ((hi.integrable_sq.const_mul 2).add (hj.const_mul 2)) (ae_of_all _ fun z => ?_)
  simp only [J, noiseErr, Pi.add_apply, Pi.sub_apply, ← impulse_difference]
  generalize gridImpulse n T z.1 z.2.2 p = g'
  generalize freeImpulse T z.1 z.2.2 p = f'
  nlinarith only [sq_nonneg ((g'-f') * B z - g' * (G z-B z))]

set_option maxHeartbeats 550000 in
theorem stable_row (hn : 0 < n) (hT : 0 < T)
    (hx : confined T X) (hy : confined T Y)
    (hb : confined T B) (hg : confined T G)
    (mb : Measurable B) (mg : Measurable G)
    (ib : MemLp B 2 (planeNoise P)) (ig : MemLp G 2 (planeNoise P))
    (h₁ : GridRow D S hK μ n T X G) (h₂ : FreeRow D S hK μ T Y B) :
    ∀ᵐ p ∂volume, (∫ ω, row (X-Y) p ω ^ 2 ∂P) ≤
      multiplier a K S * fixedCost P μ T B n p +
      4 * multiplier a K S * feed P n T (G-B) p := by
  have hsq := (grid_square hn hT (le_refl 0) measurable_fst measurable_snd.snd
    (mg.sub mb) (weighted_mem (ig.sub ib) (confines_sub hg hb) le_rfl)).prod_left_ae
  simp only [damped, weight, zero_mul,neg_zero,Real.exp_zero,one_mul] at hsq
  filter_upwards [h₁,h₂,hsq,noiseErr_sections hT hn measurable_fst measurable_snd.snd mb ib]
    with p hp hq hj hi
  have hm := (multiplier_pos a K S).le
  by_cases h : p ∈ slab T
  · have hread := reads_bound (d := seedError μ n T p) (hp h) (hq h)
    have he (ω : Ω) : seedError μ n T p + (row X p ω - startValue n μ p.1 p.2) -
        (row Y p ω - lineStart μ p) = row (X-Y) p ω := by
      rw [← seed_sub hn h]
      simp only [row, Pi.sub_apply]
      ring
    simp only [he] at hread
    refine hread.trans ?_
    have hle := mul_le_mul_of_nonneg_left (kernel_row hb hg hi hj)
      (show 0 ≤ 2 * variance a K S from mul_nonneg (by norm_num) (variance_nn ..))
    refine (add_le_add le_rfl hle).trans ?_
    have hm' : variance a K S ≤ multiplier a K S := le_max_right _ _
    have ht : 1 ≤ multiplier a K S := le_max_left _ _
    let N := ∫ z, noiseErr n T Prod.fst (fun z => z.2.2) B p z ^ 2 ∂planeNoise P
    have hn' : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
    change 2 * seedError μ n T p ^ 2 + 2 * variance a K S * (2 * N +
      2 * feed P n T (G-B) p) ≤ multiplier a K S * (2 * seedError μ n T p ^ 2 + 4 * N) + _
    linarith only [mul_le_mul_of_nonneg_right hm' hn', mul_le_mul_of_nonneg_right hm'
      (feed_nn P n T (G-B) p), mul_le_mul_of_nonneg_right ht (sq_nonneg (seedError μ n T p))]
  · have hz : row (X-Y) p = 0 := funext fun ω =>
      confines_sub hx hy (p.1,ω,p.2) fun hh => h ⟨hh,Set.mem_univ _⟩
    rw [hz]
    simpa using add_nonneg (mul_nonneg hm (fixedCost_nn P μ T B n p))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hm) (feed_nn P n T (G-B) p))

theorem stable_weight (hn : 0 < n) (hT : 0 < T) (hη : 0 ≤ η)
    (hx : confined T X) (hy : confined T Y)
    (hb : confined T B) (hg : confined T G)
    (mb : Measurable B) (mg : Measurable G)
    (ib : MemLp B 2 (planeNoise P)) (ig : MemLp G 2 (planeNoise P))
    (ix : MemLp X 2 (planeNoise P)) (iy : MemLp Y 2 (planeNoise P))
    (h₁ : GridRow D S hK μ n T X G) (h₂ : FreeRow D S hK μ T Y B) :
    energy P η (X-Y) ≤ multiplier a K S * (∫ p, fixedCost P μ T B n p) +
      4 * multiplier a K S * ∫ p : ℝ × ℝ, weight η p.1 * feed P n T (G-B) p := by
  obtain ⟨ha,he⟩ := energy_rows (weighted_mem (ix.sub iy) (confines_sub hx hy) hη)
  have hgf : Integrable (fun p : ℝ × ℝ => weight η p.1 * feed P n T (G-B) p) :=
    grid_row_integrable hn hT hη measurable_fst measurable_snd.snd (mg.sub mb)
      (weighted_mem (ig.sub ib) (confines_sub hg hb) hη)
  have hfc := (fixedCost_int μ hn hT mb ib).const_mul (multiplier a K S)
  rw [he, ← integral_const_mul, ← integral_const_mul, ← integral_add hfc (hgf.const_mul _)]
  refine integral_mono_ae ha (hfc.add (hgf.const_mul _)) ?_
  filter_upwards [stable_row hn hT hx hy hb hg mb mg ib ig h₁ h₂] with p hp
  have hw := (weight_pos η p.1).le
  have hm := (multiplier_pos a K S).le
  have hn' := mul_nonneg hm (fixedCost_nn P μ T B n p)
  by_cases h : p ∈ slab T
  · refine (mul_le_mul_of_nonneg_left hp hw).trans ?_
    rw [mul_add, mul_left_comm _ (4 * multiplier a K S)]
    exact add_le_add (mul_le_of_le_one_left hn' (weight_le hη h.1.1.le)) le_rfl
  · have hz : row (X-Y) p = 0 := funext fun ω =>
      confines_sub hx hy (p.1,ω,p.2) fun hh => h ⟨hh,Set.mem_univ _⟩
    simp only [hz,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      integral_zero,mul_zero,Pi.add_apply]
    exact add_nonneg hn' (mul_nonneg (mul_nonneg (by norm_num) hm)
      (mul_nonneg hw (feed_nn _ _ _ _ _)))

end Unified.Theory12.DC30
end

#check Unified.Theory12.DC30.kernel_row
#print axioms Unified.Theory12.DC30.kernel_row
#check Unified.Theory12.DC30.stable_row
#print axioms Unified.Theory12.DC30.stable_row
#check Unified.Theory12.DC30.stable_weight
#print axioms Unified.Theory12.DC30.stable_weight
