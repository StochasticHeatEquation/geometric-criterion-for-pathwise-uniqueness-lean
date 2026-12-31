import L43.Profile

/-! Explicit deterministic mass budgets give expectation L² and eventually
recover each sample path. The uncut initial measure is only F₀-measurable. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
open SHEUnified.R2 Unified.Theory07.Killing

variable {n : ℕ} (I : Inserts F n) {ξ : Ω → FiniteMeasure ℝ}
    (K : ℝ × ℝ → ℝ → ℝ) (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] Theory10.Window.slab K T (s,y))
    (V : Theory10.Window)

include hk ha in
theorem cost_bound (ξ : Ω → FiniteMeasure ℝ) (T : ℝ≥0) (ω : Ω) :
    LinearInputs16.cost T 0 (slice (forcing I K ξ) ω) ≤
      ENNReal.ofReal (heatNorm T * (((ξ ω).mass + ∑ i, (I.mass i ω).mass : ℝ≥0) : ℝ)) ^ 2 := by
  have he := (forcing_eq I K ξ T ω).trans (output_eq A I K hk ha ξ T ω).symm
  rw [cost_congr he 0]
  simp only [LinearInputs16.cost,w,zero_div,neg_zero,zero_mul,Real.exp_zero,one_mul]
  have hm : Clock.spaceTime T ≤ volume := by rw [spaceTime_eq]; exact Measure.restrict_le_self
  rw [← lp_sq ((Lp.memLp (output A I ξ T ω)).aestronglyMeasurable.mono_measure hm)]
  apply pow_le_pow_left₀ zero_le
  refine (eLpNorm_mono_measure _ hm).trans ?_
  rw [← Lp.eNorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (output_norm A I ξ T ω)

def clip (ξ : Ω → FiniteMeasure ℝ) (B : ℝ≥0) (ω : Ω) :=
  if (ξ ω).mass ≤ B then ξ ω else 0

theorem clip_meas (hξ : Measurable[F 0] ξ) (B : ℝ≥0) : Measurable[F 0] (clip ξ B) :=
  Measurable.ite (measurableSet_le (Inserts.mass_known.comp hξ) measurable_const)
    hξ measurable_const

omit m in
theorem clip_le (ξ : Ω → FiniteMeasure ℝ) (B : ℝ≥0) (ω : Ω) :
    (clip ξ B ω).mass ≤ B := by
  unfold clip
  split
  · assumption
  · simp

include hk ha in
theorem budget_energy (ξ : Ω → FiniteMeasure ℝ) (T : ℝ≥0) (r b : ℝ≥0) :
    energy P T 0 (forcing (I.limit b) K (clip ξ r)) ≠ ∞ := by
  let C := ENNReal.ofReal (heatNorm T * ((r + b : ℝ≥0) : ℝ)) ^ 2
  have h0 : (∫⁻ _ : Ω, C ∂P) ≠ ∞ := by simp [C]
  apply ne_top_of_le_ne_top h0
  apply lintegral_mono
  intro ω
  refine (cost_bound A (I.limit b) K hk ha (clip ξ r) T ω).trans ?_
  exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (NNReal.coe_le_coe.mpr (add_le_add (clip_le ξ r ω) (I.budget b ω)))
    (by unfold heatNorm; positivity))) 2

def insertStop (ξ : Ω → FiniteMeasure ℝ) (k : ℕ) :=
  eventTime {ω | (ξ ω).mass ≤ (k : ℝ≥0)} (I.hit k)

theorem insert_cover (ξ : Ω → FiniteMeasure ℝ) (T : ℝ≥0) (ω : Ω) :
    ∀ᶠ k in atTop, (T : WithTop ℝ≥0) ≤ insertStop I ξ k ω := by
  obtain ⟨n,hn⟩ := exists_nat_gt (ξ ω).mass
  filter_upwards [eventually_ge_atTop n,I.eventually_same ω] with k hk h
  have h0 : ω ∈ {ω | (ξ ω).mass ≤ (k : ℝ≥0)} := hn.le.trans (by exact_mod_cast hk)
  rw [insertStop,eventTime,ite_eq_left h0,h.2]
  exact le_top

theorem insert_same (ξ : Ω → FiniteMeasure ℝ) (T : ℝ≥0) (k : ℕ) (ω : Ω) :
    ∀ᵐ p ∂Clock.spaceTime T, (p.1.toNNReal : WithTop ℝ≥0) ≤ insertStop I ξ k ω →
      data (I.limit k) K (clip ξ k) ω p = data I K ξ ω p := by
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  by_cases h : (ξ ω).mass ≤ (k : ℝ≥0)
  · simp only [insertStop,eventTime,mem_ofPred_eq,ite_eq_left h]
    intro hs
    rw [data,I.input_eq _ _ _ hs,data]
    simp only [beforeInput,initial,clip,ite_eq_left h]
  simp only [insertStop,eventTime,mem_ofPred_eq,ite_eq_right h]
  intro hz
  exact False.elim ((not_le.mpr (Real.toNNReal_pos.mpr hp.1)) (WithTop.coe_le_coe.mp hz))

def insertBudgets (A : Heat) (I : Inserts F n) (K : ℝ × ℝ → ℝ → ℝ)
    (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] Theory10.Window.slab K T (s,y))
    (hξ : Measurable[F 0] ξ) (T : ℝ≥0) : Budgets F P T (data I K ξ) where
  Q k := data (I.limit k) K (clip ξ k)
  τ := insertStop I ξ
  stop k := eventTime_stop (measurableSet_le (Inserts.mass_known.comp hξ) measurable_const)
    (I.stop_hit k)
  cover := ae_of_all _ (insert_cover I ξ T)
  same k := ae_of_all _ (insert_same I K ξ T k)
  sq k := ⟨forcing (I.limit k) K (clip ξ k),forcing_pred _ K hk (clip_meas hξ k),
    budget_energy A I K hk ha ξ T k k,ae_of_all _ (forcing_eq _ K _ T)⟩

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.insertBudgets
