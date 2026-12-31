import L14Gap.Drift

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12
namespace SHEUnified.L14Gap
variable {K : Law} {k b α γ : ℝ}

variable {C R : ℝ}

theorem unit_of_smoothing [∀ t, IsMarkovKernel (K t)]
    (starts : ∀ μ : State, startInput K b C μ.val) (hz : ∀ t, K t 0 = Measure.dirac 0)
    (z : scaling K k) (hk : 0 ≤ k)
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (hr : 0 < R)
    (off : ∀ μ : FM, R < moment μ 1 → readQ K focus k b wide μ ≤ b * Real.sqrt b * wide μ)
    (aux : ∀ u ∈ ({1/8, 3/8} : Set ℝ), ∀ μ : FM, R < moment μ 1 →
      readQ K focus k b (wideAux u) μ ≤ b * Real.sqrt b * wideAux u μ)
    (gate : zeroGate K k b)
    (sm : Smoothing (transition K k b) V (modulus Y cost (1/8)))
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
  obtain ⟨M,hm,bounded⟩ := bounded_drift_zero hb (law b bc) gate hr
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

theorem driver_of_smoothing [∀ t, IsMarkovKernel (K t)]
    (starts : ∀ μ : State, driverStart K b C μ.val) (hz : ∀ t, K t 0 = Measure.dirac 0)
    (z : scaling K k) (hk : 1/2 ≤ k)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (gate : zeroGate K k b)
    (sm : Smoothing (transition K k b) V (modulus Y cost (1/8)))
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
  have h : b ∈ Ioo (0:ℝ) (1/16) := ⟨hb.1,by linarith [hb.2]⟩
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have all (μ : FM) : unitState K μ := by
    by_cases a : μ = 0
    · rw [a]
      exact absorbing_unit hz
    exact (starts ⟨μ,a⟩).1
  have law := heat_of_unit z (fun μ => (all μ).2.2) (fun μ => (all μ).1) b ⟨bi.1,bi.2.le⟩
  have tail : tail26 K b C := fun μ => (starts μ).2
  obtain ⟨R,hr,big⟩ := large_drift bi law (critical_scale hb hk) tail
  have old (μ : State) : startInput K b C μ.val :=
    ⟨(starts μ).1,tail26_short tail μ⟩
  refine unit_of_smoothing old hz z (by linarith : 0 ≤ k) h hr ?_ ?_ gate sm vague access hc
    hB hd ph cover num events weights
  · intro μ high
    have e : rawWeight (1/4) 8 = wide :=
      (raw_restore (by norm_num : (0:ℝ)<1/4) 8).symm.trans restore_V
    rw [← e]
    exact big μ high (1/4) ⟨by norm_num,by norm_num⟩ 8 ⟨le_rfl,by norm_num⟩
  · intro u hu μ high
    have up : u ∈ Icc (1/8:ℝ) (3/8) := by
      simp only [mem_insert_iff,mem_singleton_iff] at hu
      rcases hu with rfl|rfl <;> norm_num [mem_Icc]
    have pu : 0 < u := by linarith [up.1]
    have e : rawWeight u 12 = wideAux u := (raw_restore pu 12).symm.trans (restore_aux pu)
    rw [← e]
    exact big μ high u up 12 ⟨by norm_num,le_rfl⟩

theorem actual_of_smoothing (actual : actualLaw.{0} K α γ)
    (tail : tail26 K b C) (z : scaling K (powerIndex α γ))
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (sm : Smoothing (transition K (powerIndex α γ) b) V (modulus Y cost (1/8)))
    (vague : testSmoothing (transition K (powerIndex α γ) b) (1/8)) (access : zoomAccess K (powerIndex α γ) b)
    {B D : ℝ} (hB : 0 < B) (hd : 0 < D)
    {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {H : Set Ω} (ph : 0 < p.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → FM}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ B * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, p.real (A n i) ≤ B * readQ K focus (powerIndex α γ) (b^n) wide (x n i))
    (weights : ∀ n i, wide (x n i) ≤ D) :
    let r := radius (transition K (powerIndex α γ) b)
    let ρ := Real.log r / Real.log b
    radiusLimit (transition K (powerIndex α γ) b) r ∧ r ∈ Ico (b ^ (1/2:ℝ)) 1 ∧
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    (∃ F, discreteLimit K (powerIndex α γ) b r (1/8) F ∧ positiveBoxes (restoreZero 0 F) ∧
      @Measurable State ℝ (borel State) inferInstance F ∧
      ∃ S, 0 ≤ S ∧ spectralHolder (restoreZero 0 F) S (1/8)) ∧
    ∃ G : FM → ℝ, Measurable G ∧ @Measurable FM ℝ (borel FM) inferInstance G ∧ G 0 = 0 ∧
      (∀ μ, 0 ≤ G μ ∧ G μ ≤ wide μ) ∧ (∀ μ, μ ≠ 0 → 0 < G μ) ∧
      (⨆ μ : State, G μ.val / wide μ.val) = 1 ∧ positiveBoxes G ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) s G μ = s ^ ρ * G μ := by
  obtain ⟨laws,unit,hz⟩ := actual_states actual
  let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov laws
  obtain ⟨ν⟩ := inhabited_state
  have hc : 0 ≤ C := (mul_nonneg (pow_nonneg (by linarith [zn ν] : 0 ≤ 1+Z ν) 26)
    (show 0 ≤ down K b ν.val from measureReal_nonneg)).trans (tail ν)
  have start (μ : State) : driverStart K b C μ.val := ⟨unit μ.val,tail μ⟩
  exact driver_of_smoothing start hz z (power_half actual) hb
    (actual_zero_gate actual ⟨hb.1,by linarith [hb.2]⟩) sm vague access hc
    hB hd ph cover num events weights

end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.actual_of_smoothing
