import Unified.Local17.DriverInputs
import Unified.Local17.BoundedDrift

/-! Spectral normalization from the original driver's centered unit
readings. Only the tail at physical time 1-b is a deviation input.
Zero is handled separately, since Solution excludes the zero start. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {K : Law} {b k R C : ℝ}

theorem absorbing_unit (hz : ∀ t, K t 0 = Measure.dirac 0) : unitState K 0 := by
  refine ⟨hz 0,fun t s => ?_,fun d hd => ?_⟩
  · rw [hz,hz,Measure.dirac_bind (K s).measurable,hz]
  · unfold meanAt
    rw [hz,moment_zero]
    have m := (moment_meas hd).stronglyMeasurable
    exact ⟨integrable_dirac' m (by finiteness),(integral_dirac' _ _ m).trans (moment_zero d)⟩

theorem unit_spectral [∀ t, IsMarkovKernel (K t)]
    (starts : ∀ μ : State, startInput K b C μ.val) (hz : ∀ t, K t 0 = Measure.dirac 0)
    (z : scaling K k) (hk : 0 ≤ k)
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (hr : 0 < R)
    (off : ∀ μ : FM, R < moment μ 1 → readQ K focus k b wide μ ≤ b * Real.sqrt b * wide μ)
    (aux : ∀ u ∈ ({1/8, 3/8} : Set ℝ), ∀ μ : FM, R < moment μ 1 →
      readQ K focus k b (wideAux u) μ ≤ b * Real.sqrt b * wideAux u μ)
    (surv : localSurvival K k b)
    (vague : testSmoothing (transition K k b) (1/8)) (access : zoomAccess K k b)
    (hc : 0 ≤ C)
    {B D : ℝ} (hB : 0 < B) (hd : 0 < D)
    {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {H : Set Ω} (ph : 0 < p.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → FM}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ B * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, p.real (A n i) ≤ B * readQ K focus k (b^n) wide (x n i))
    (weights : ∀ n i, wide (x n i) ≤ D) :
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    radiusLimit (transition K k b) r ∧ r ∈ Ico (b ^ (1/2:ℝ)) 1 ∧
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    (∃ F, discreteLimit K k b r (1/8) F ∧ positiveBoxes (restoreZero 0 F) ∧
      @Measurable State ℝ (borel State) inferInstance F ∧
      ∃ S, 0 ≤ S ∧ spectralHolder (restoreZero 0 F) S (1/8)) ∧
    ∃ G : FM → ℝ, Measurable G ∧ @Measurable FM ℝ (borel FM) inferInstance G ∧ G 0 = 0 ∧
      (∀ μ, 0 ≤ G μ ∧ G μ ≤ wide μ) ∧ (∀ μ, μ ≠ 0 → 0 < G μ) ∧
      (⨆ μ : State, G μ.val / wide μ.val) = 1 ∧ positiveBoxes G ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s G μ = s ^ ρ * G μ := by
  have all (μ : FM) : unitState K μ := by
    by_cases h : μ = 0
    · rw [h]
      exact absorbing_unit hz
    exact (starts ⟨μ,h⟩).1
  have tail : fixedTail K b C := fun μ => (starts μ).2
  have ini := fun μ => (all μ).1
  have one : unitMean K := fun μ => (all μ).2.2
  have sem (t s : ℝ≥0) : K s ∘ₖ K t = K (t+s) := by
    ext μ A hA
    rw [Kernel.comp_apply,(all μ).2.1 t s]
  have law := heat_of_unit z one ini
  have narrow := narrow_of_unit z one ini
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have bc : b ∈ Ioc (0:ℝ) 1 := ⟨bi.1,bi.2.le⟩
  have gate := gate_of_local z one ini hb surv
  have sm := smoothing_of_gate bc (law b bc) gate
  obtain ⟨M,hm,bounded⟩ := bounded_drift hb (law b bc) gate hr
    (Real.rpow_pos_of_pos hb.1 (3/2:ℝ))
  have hit := short_hits_of_means law narrow (scale_law z sem) bi access
  obtain ⟨L,hL,win⟩ := window_of_tail_means law narrow (scale_law z sem) bi hk hc tail
  have main (μ : State) (h : μ ∉ box Y Z M) :
      act (transition K k b) V μ ≤ b^(3/2:ℝ)*V μ := by
    by_cases t : Z μ ≤ R
    · exact bounded μ h t (1/4) ⟨by norm_num,by norm_num⟩ 8 (by norm_num)
    have a := off μ.val (lt_of_not_ge t)
    rw [← restore_V,read_act (f:=V) (measurable_weight my mz (1/4) 8),restoreZero_val,Real.sqrt_eq_rpow] at a
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hb.1,Real.rpow_one]
    exact a
  have up (u : ℝ) (hu : u ∈ ({1/8, 3/8} : Set ℝ)) : u ∈ Icc (1/8:ℝ) (3/8) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hu
    rcases hu with rfl|rfl <;> norm_num [mem_Icc]
  have aux' (u : ℝ) (hu : u ∈ ({1/8, 3/8} : Set ℝ)) (μ : State) (h : μ ∉ box Y Z M) :
      act (transition K k b) (auxWeight Y Z u) μ ≤ b^(3/2:ℝ)*auxWeight Y Z u μ := by
    by_cases t : Z μ ≤ R
    · exact bounded μ h t u (up u hu) 12 le_rfl
    have a := aux u hu μ.val (lt_of_not_ge t)
    have pu : 0 < u := by linarith [(up u hu).1]
    rw [← restore_aux pu,read_act (f:=auxWeight Y Z u) (measurable_weight my mz u 12),restoreZero_val,Real.sqrt_eq_rpow] at a
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hb.1,Real.rpow_one]
    exact a
  refine kernel_bridge_control law sem z hb hm main aux' sm vague access hit hL
    (short_control_of_window hb.1 law win) hB hd ph cover num ?_ weights
  intro n i
  rw [wide_powers bi ini law (scale_law z sem)]
  exact events n i

end Unified.Local17.Physical

#check Unified.Local17.Physical.absorbing_unit
#print axioms Unified.Local17.Physical.absorbing_unit
#check Unified.Local17.Physical.unit_spectral
#print axioms Unified.Local17.Physical.unit_spectral
