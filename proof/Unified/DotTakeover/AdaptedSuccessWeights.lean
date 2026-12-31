import Unified.DotTakeover.Success
import Unified.DotTakeover.SuccessMean

open MeasureTheory Filter Set
open scoped NNReal
noncomputable section

namespace Group01.SuccessWeights

variable {Ω : Type*}

def prefixEvent (A : ℕ → Set Ω) (i : ℕ) : Set Ω := {ω | ∀ j ≤ i, ω ∈ A j}

def hit (A : ℕ → Set Ω) (i : ℕ) : Ω → ℝ := (A i).indicator (fun _ => (1 : ℝ))

-- Real division is total. The lemma below also verifies the zero convention explicitly.
def factor (A : ℕ → Set Ω) (p : ℕ → Ω → ℝ) (a : ℝ) (i : ℕ) : Ω → ℝ :=
  (prefixEvent A i).indicator (fun ω => a * hit A (i+1) ω / p i ω)

def weight (A : ℕ → Set Ω) (p : ℕ → Ω → ℝ) (a : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  hit A 0 ω * ∏ j ∈ Finset.range i, factor A p a j ω

variable (A : ℕ → Set Ω) (p : ℕ → Ω → ℝ) (a : ℝ)

theorem factor_zero (i : ℕ) (ω : Ω) (h : ω ∉ prefixEvent A i ∨ p i ω = 0) :
    factor A p a i ω = 0 := by
  by_cases hw : ω ∈ prefixEvent A i
  · have hz : p i ω = 0 := h.resolve_left (fun hn => hn hw)
    rw [factor, indicator_of_mem hw, hz, div_zero]
  · exact indicator_of_notMem hw _

theorem start : weight A p a 0 = hit A 0 := by
  funext ω
  simp [weight]

theorem append (i : ℕ) (ω : Ω) :
    weight A p a (i+1) ω = weight A p a i ω * factor A p a i ω := by
  simp only [weight, Finset.prod_range_succ, mul_assoc]

theorem weight_off (i : ℕ) (ω : Ω) (h : ω ∉ prefixEvent A i) :
    weight A p a i ω = 0 := by
  induction i with
  | zero =>
    have hx : ω ∉ A 0 := by simpa [prefixEvent] using h
    rw [start, hit, indicator_of_notMem hx]
  | succ i ih =>
    rw [append]
    by_cases hw : ω ∈ prefixEvent A i
    · have hx : ω ∉ A (i+1) := by
        intro he
        apply h
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with hje | hjl
        · rw [hje]; exact he
        · exact hw j (Nat.le_of_lt_succ hjl)
      rw [factor, indicator_of_mem hw, hit, indicator_of_notMem hx]
      simp
    · rw [ih hw, zero_mul]

theorem step_formula (i : ℕ) :
    weight A p a (i+1) =
      (fun ω => a * weight A p a i ω / p i ω) * hit A (i+1) := by
  funext ω
  rw [append, Pi.mul_apply]
  by_cases hw : ω ∈ prefixEvent A i
  · rw [factor, indicator_of_mem hw]
    simp only [div_eq_mul_inv]
    ring
  · simp only [weight_off A p a i ω hw, zero_mul, mul_zero, zero_div]

variable [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def clock (b t : ℝ) (i : ℕ) : ℝ≥0 := (t - b^i).toNNReal

theorem clock_mono {b : ℝ} (hb : 0 < b) (hb' : b < 1) (t : ℝ) :
    Monotone (clock b t) := by
  intro i j hij
  exact Real.toNNReal_mono (sub_le_sub_left (pow_le_pow_of_le_one hb.le hb'.le hij) t)

theorem clock_value {b t : ℝ} (hb : 0 < b) (hb' : b < 1) (ht : 1 ≤ t) (i : ℕ) :
    (clock b t i : ℝ) = t - b^i :=
  Real.coe_toNNReal _ (sub_nonneg.mpr ((pow_le_one₀ hb.le hb'.le).trans ht))

def prob (ℱ : Filtration ℝ≥0 m₀) (b t : ℝ) (A : ℕ → Set Ω) (i : ℕ) : Ω → ℝ :=
  μ[hit A (i+1) | ℱ (clock b t i)]

-- All the random inputs of this statement are the given events and filtration.
set_option maxHeartbeats 800000 in
theorem adapted_success_weights (ℱ : Filtration ℝ≥0 m₀)
    {T b r t : ℝ} {N : ℕ} (_hT : 1 ≤ T) (hb : 0 < b) (hb' : b < 1)
    (hr : 0 < r) (_hN : 1 ≤ N) (ht : 1 ≤ t) (htT : t ≤ T)
    (A : ℕ → Set Ω) (hA : ∀ i ≤ N, MeasurableSet[ℱ (clock b t i)] (A i))
    (hlower : ∀ i < N, ∀ᵐ ω ∂(μ.restrict (prefixEvent A i)), b^r ≤ prob μ ℱ b t A i ω) :
    let S := weight A (prob μ ℱ b t A) (b^r) N
    Measurable[ℱ (clock b t N)] S ∧ Integrable S μ ∧
    (∀ ω, ω ∉ prefixEvent A N → S ω = 0) ∧
    (∀ᵐ ω ∂μ, 0 ≤ S ω ∧ S ω ≤ 1) ∧
    (∫ ω, S ω ∂μ) = μ.real (A 0) * (b^N)^r ∧
    ∀ v : ℝ, 0 ≤ v → v ≤ t - b^N →
      μ[S | ℱ v.toNNReal] ≤ᵐ[μ] fun _ =>
        max (max 1 (b^(-r))) (T^r) * (b^N)^r * (t-v)^(-r) := by
  classical
  let m := fun i => ℱ (clock b t i)
  let p := prob μ ℱ b t A
  let a := b^r
  let W := weight A p a
  have ha : 0 < a := Real.rpow_pos_of_pos hb r
  have hm : Monotone m := by
    intro i j hij
    exact ℱ.mono (clock_mono hb hb' t hij)
  have hamb (i : ℕ) : m i ≤ m₀ := ℱ.le _
  have hp (i : ℕ) (hi : i < N) : ∀ᵐ ω ∂μ, ω ∈ prefixEvent A i → a ≤ p i ω := by
    have hem : MeasurableSet (prefixEvent A i) := by
      have eq : prefixEvent A i = ⋂ j ∈ Finset.range (i+1), A j := by
        ext ω
        simp only [prefixEvent, mem_setOf_eq, mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
      rw [eq]
      exact Finset.measurableSet_biInter _ fun j hj =>
        hamb j _ (hA j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi.le))
    exact (ae_restrict_iff' (p := fun ω => a ≤ p i ω) hem).mp (hlower i hi)
  have hI (i : ℕ) (hi : i ≤ N) : Measurable[m i] (hit A i) :=
    measurable_const.indicator (hA i hi)
  have hP (i : ℕ) : Measurable[m i] (p i) :=
    (stronglyMeasurable_condExp (μ := μ) (m := m i) (f := hit A (i+1))).measurable
  have hw0 : W 0 = hit A 0 := start A p a
  have recW (i : ℕ) : W (i+1) = (fun ω => a * W i ω / p i ω) * hit A (i+1) :=
    step_formula A p a i
  have adapted (i : ℕ) (hi : i ≤ N) : Measurable[m i] (W i) := by
    induction i with
    | zero => rw [hw0]; exact hI 0 hi
    | succ i ih =>
      have hw := ih (by omega)
      have hq : Measurable[m i] (fun ω => a * W i ω / p i ω) :=
        (hw.const_mul a).div (hP i)
      rw [recW]
      exact (hq.mono (hm (Nat.le_succ i)) le_rfl).mul (hI (i+1) hi)
  have bounds (i : ℕ) (hi : i ≤ N) : ∀ᵐ ω ∂μ, 0 ≤ W i ω ∧ W i ω ≤ 1 := by
    induction i with
    | zero =>
      rw [hw0]
      exact Eventually.of_forall fun ω => by
        by_cases h : ω ∈ A 0 <;> simp [hit, h]
    | succ i ih =>
      have hprev := ih (by omega)
      filter_upwards [hprev, hp i (by omega)] with ω hw hlow
      rw [recW, Pi.mul_apply]
      by_cases hpre : ω ∈ prefixEvent A i
      · have hpa : a ≤ p i ω := hlow hpre
        have hpos : 0 < p i ω := ha.trans_le hpa
        by_cases hnext : ω ∈ A (i+1)
        · rw [hit, indicator_of_mem hnext, mul_one]
          exact ⟨div_nonneg (mul_nonneg ha.le hw.1) hpos.le,
            (div_le_one hpos).mpr ((mul_le_of_le_one_right ha.le hw.2).trans hpa)⟩
        · simp [hit, hnext]
      · have hz : W i ω = 0 := weight_off A p a i ω hpre
        simp [hz]
  have intW (i : ℕ) (hi : i ≤ N) : Integrable (W i) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (((adapted i hi).mono (hamb i) le_rfl).aestronglyMeasurable) ?_
    filter_upwards [bounds i hi] with ω hw
    rw [Real.norm_eq_abs, abs_of_nonneg hw.1]
    exact hw.2
  have step (i : ℕ) (hi : i < N) :
      μ[W (i+1) | m i] =ᵐ[μ] a • W i := by
    have hi' : i+1 ≤ N := hi
    have hiI : Integrable (hit A (i+1)) μ :=
      (integrable_const (1 : ℝ)).indicator (hamb (i+1) _ (hA (i+1) hi'))
    have hpos : ∀ᵐ ω ∂μ, W i ω ≠ 0 → 0 < p i ω := by
      filter_upwards [hp i hi] with ω hω
      intro hn
      have hpre : ω ∈ prefixEvent A i := by
        by_contra h
        exact hn (weight_off A p a i ω h)
      exact ha.trans_le (hω hpre)
    have hmQ : StronglyMeasurable[m i] (fun ω => a * W i ω / p i ω) :=
      (((adapted i hi.le).const_mul a).div (hP i)).stronglyMeasurable
    have hiQ : Integrable ((fun ω => a * W i ω / p i ω) * hit A (i+1)) μ := by
      rw [← recW]
      exact intW (i+1) hi'
    rw [recW]
    exact Group01.success_factor (m₀ := m₀) (μ := μ) (m := m i) a (W i) (hit A (i+1))
      hiI hpos hmQ hiQ
  refine ⟨adapted N le_rfl, intW N le_rfl, weight_off A p a N, bounds N le_rfl, ?_, ?_⟩
  · exact Group01.success_mean (m₀ := m₀) (μ := μ) m W b r hb N (A 0)
      (hamb 0 _ (hA 0 (Nat.zero_le N))) hw0 (fun i _ => hamb i) step
  intro v hv hvN
  have hex : ∃ j : ℕ, v ≤ t - b^j := ⟨N, hvN⟩
  let i := Nat.find hex
  have hi : i ≤ N := Nat.find_min' hex hvN
  have hvi : v ≤ t - b^i := Nat.find_spec hex
  have hmvi : ℱ v.toNNReal ≤ m i := ℱ.mono (Real.toNNReal_mono hvi)
  have hn : i + (N-i) = N := Nat.add_sub_of_le hi
  have hce := Group01.success_bound (m₀ := m₀) (μ := μ) m (ℱ v.toNNReal) (ℱ.le _) W a ha.le
    i (N-i) (intW i hi) ((bounds i hi).mono fun _ h => h.2)
    (fun j hij _ => ⟨hmvi.trans (hm hij), hamb j⟩)
    (fun j _ hj => step j (by omega))
  have hs : 0 < t-v := by linarith only [hvN, pow_pos hb N]
  have window : (i = 0 ∧ t-v ≤ T) ∨ (0 < i ∧ t-v ≤ b^(i-1)) := by
    by_cases h : i = 0
    · exact Or.inl ⟨h, by linarith⟩
    have hlt : i-1 < i := by omega
    have hprev : ¬v ≤ t - b^(i-1) := Nat.find_min hex hlt
    exact Or.inr ⟨Nat.pos_of_ne_zero h, by linarith [lt_of_not_ge hprev]⟩
  have htbound := Group01.success_time b r T (t-v) hb hr hs i (N-i) window
  rw [hn] at hce htbound
  filter_upwards [hce] with ω hw
  exact hw.trans htbound

#print axioms factor_zero
#print axioms adapted_success_weights
end Group01.SuccessWeights
