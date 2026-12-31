import Unified.Theory11.AtomicHilbertClock14
import Actual.Layers

/-! Atomic compensation on a selected set of a marked driver.
The driver used here is the ambient marked PRM from the handoff.
The finite-dimensional argument uses only the within-mark second moment. -/
open MeasureTheory Filter Set Unified.Tail Unified.Stable
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEG14.Noise

variable {Ω ι E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {b : HilbertBasis ι ℝ E} {H : ℝ≥0 → Ω → ℝ → E}
  {α : Index} {T r : ℝ≥0} {w : ℝ → ℝ}

def field (w : ℝ → ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) (r T : ℝ≥0) (z : Ω × Point) :=
  (Ioc r T).indicator (fun s => H s z.1 z.2.2.1 * w z.2.2.2) z.2.1

theorem field_pred {K : ℝ≥0 → Ω → ℝ → ℝ} (p : Pred F K)
    (hw : Measurable w) (r T : ℝ≥0) : MarkedPredictable F (field w K r T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := SheTheorem.Picard.predictable_time (F := F)
  have hx : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.1) :=
    measurable_fst.comp measurable_snd
  unfold MarkedPredictable
  convert Measurable.indicator ((Measurable.comp p (measurable_fst.prodMk hx)).mul
    (hw.comp (measurable_snd.comp measurable_snd)))
    ((ht.comp measurable_fst) (show MeasurableSet (Ioc r T) from measurableSet_Ioc)) using 1
  ext z
  simp [field, indicator, Function.comp_def]

theorem mark_square (α : Index) {n : ℕ} (hn : 0 < n) {A : Set ℝ}
    (hA : MeasurableSet A) (hν : marks α A = 2 * (n:ℝ≥0∞)^2) :
    (∫⁻ z, ‖A.indicator (fun _ => (n:ℝ)⁻¹) z‖ₑ ^ (2:ℕ) ∂marks α) = 2 := by
  have e : (fun z => ‖A.indicator (fun _ => (n:ℝ)⁻¹) z‖ₑ ^ (2:ℕ)) =
      A.indicator (fun _ => ((n:ℝ≥0∞)⁻¹)^2) := by
    funext z
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, indicator_of_mem hz, Real.eNorm_of_nonneg (by positivity),
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    · simp [hz]
  rw [e, lintegral_indicator hA, setLIntegral_const, hν, ← ENNReal.inv_pow,
    mul_comm, mul_assoc, ENNReal.mul_inv_cancel (by positivity)
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)), mul_one]

theorem time_clock (K : ℝ≥0 → Ω → ℝ → E) (r T : ℝ≥0) (ω : Ω) :
    (∫⁻ s in Ioc r T, ∫⁻ y, ‖K s ω y‖ₑ ^ (2:ℕ) ∂volume
      ∂((volume : Measure ℝ).comap NNReal.toReal)) = clock 2 r T K ω := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (r:ℝ) (T:ℝ) = Ioc r T := by ext s; simp
  let f := fun s : ℝ => ∫⁻ y, ‖K s.toNNReal ω y‖ₑ ^ (2:ℕ)
  have hc : (∫⁻ s in Ioc (r:ℝ) (T:ℝ), f s) =
      ∫⁻ s in Ioc r T, f (s:ℝ) ∂((volume : Measure ℝ).comap NNReal.toReal) := by
    rw [← he.lintegral_map f, ← hpre, ← Measure.restrict_map he.measurable measurableSet_Ioc,
      he.map_comap, NNReal.range_coe, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (r:ℝ) (T:ℝ) ⊆ Ici 0 from
        fun _ hx => r.val_nonneg.trans hx.1.le)]
  simpa only [clock, f, Real.toNNReal_coe, ENNReal.rpow_ofNat] using hc.symm

theorem spent_squares {g : Ω × Point → ℝ} (p : Pred F H)
    (hw : Measurable w) (h2 : (∫⁻ z, ‖w z‖ₑ ^ (2:ℕ) ∂marks α) ≤ 2)
    (ω : Ω) (t : ℝ≥0) {l : ℝ} (hl : 0 < l)
    (bound : ∀ q : Point, ‖g (ω,q)‖ₑ ^ (2:ℕ) ≤
      (Ioc r T).indicator (fun s => ‖H s ω q.2.1‖ₑ ^ (2:ℕ) * (‖w q.2.2‖ₑ ^ (2:ℕ))) q.1) :
    spent α (fun z => g z / l) ω t ≤ 2 * (clock 2 r T H ω / ENNReal.ofReal (l^2)) := by
  let V := fun q : Point => ‖H q.1 ω q.2.1‖ₑ ^ (2:ℕ) * (‖w q.2.2‖ₑ ^ (2:ℕ))
  have hm : Measurable V := by
    have hk : Measurable (fun q : Point => H q.1 ω q.2.1) := by
      simpa only [Function.comp_def, Real.toNNReal_coe] using
        p.meas.comp (measurable_const (a := ω) |>.prodMk
          ((NNReal.continuous_coe.measurable.comp (measurable_fst (β := ℝ × ℝ))).prodMk
            measurable_snd.fst))
    exact (hk.eNorm.pow_const 2).mul ((hw.comp measurable_snd.snd).eNorm.pow_const 2)
  have hsq : (∫⁻ q, ‖g (ω,q)‖ₑ ^ (2:ℕ) ∂intensity α) ≤ 2 * clock 2 r T H ω := by
    have hi : (∫⁻ q, ‖g (ω,q)‖ₑ ^ (2:ℕ) ∂intensity α) ≤
        ∫⁻ q in Ioc r T ×ˢ (univ : Set (ℝ × ℝ)), V q ∂intensity α := by
      rw [← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
      refine lintegral_mono fun q => (bound q).trans_eq ?_
      by_cases hq : q.1 ∈ Ioc r T <;> simp [V, hq]
    apply hi.trans
    rw [intensity, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hm.aemeasurable, ← time_clock, ← lintegral_const_mul' _ _ (by norm_num)]
    apply lintegral_mono
    intro s
    dsimp only
    have hv : Measurable (fun q : ℝ × ℝ => V (s,q)) := hm.comp measurable_prodMk_left
    rw [lintegral_prod _ hv.aemeasurable,
      ← lintegral_const_mul' _ _ (by norm_num)]
    apply lintegral_mono
    intro y
    dsimp only [V]
    rw [lintegral_const_mul _ (hw.eNorm.pow_const 2), mul_comm (2:ℝ≥0∞)]
    exact mul_le_mul_right h2 _
  have hn := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos hl 2)).ne'
  rw [div_eq_mul_inv, ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_left hsq _)
  rw [← lintegral_mul_const' _ _ hn]
  unfold spent
  refine (lintegral_mono_set (subset_univ _)).trans ?_
  rw [Measure.restrict_univ]
  apply lintegral_mono
  intro q
  dsimp only
  refine (min_le_left ..).trans_eq ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hl,
    ENNReal.ofReal_div_of_pos hl, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow,
    ENNReal.ofReal_pow hl.le, Real.eNorm_eq_ofReal_abs]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {D : MarkedPRM α P F} {G : Set Ω} {c : ι → ℝ≥0 → Ω → ℝ}

theorem norm_of_marks {ι E : Type*} [NormedAddCommGroup E]
    (u : Finset ι) (x : ι → ℝ) (Y : E) (a : ℝ)
    (hs : ‖Y‖^2 = ∑ i ∈ u, (x i)^2) :
    ‖Real.sqrt (∑ i : u, (x i.val * a)^2)‖ₑ ^ (2:ℕ) ≤
      ‖Y‖ₑ ^ (2:ℕ) * ‖a‖ₑ ^ (2:ℕ) := by
  have hn : Real.sqrt (∑ i : u, (x i.val * a)^2) = ‖Y‖ * |a| := by
    simp only [mul_pow, ← Finset.sum_mul]
    have h : (∑ i : u, (x i.val)^2) = ‖Y‖^2 :=
      (Finset.sum_finset_coe (fun i => (x i)^2) u).trans hs.symm
    rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs]
  rw [hn,eNorm_mul,mul_pow,Real.eNorm_of_nonneg (norm_nonneg _),ofReal_norm,
    Real.eNorm_of_nonneg (abs_nonneg _),Real.eNorm_eq_ofReal_abs]

theorem projection_bound {v C P Q : ℝ≥0∞} {n : ℕ} (hn : 0 < n)
    (ht : v ≤ (16*P)/(n:ℝ≥0∞)) (hsum : P ≤ (n:ℝ≥0∞)*25*Q)
    (he : Q ≤ 8*C) : v ≤ 3200*C := by
  refine ht.trans ((ENNReal.div_le_iff (by positivity)
    (ENNReal.natCast_ne_top _)).mpr ((mul_le_mul_right hsum 16).trans ?_))
  exact (mul_le_mul_right (mul_le_mul_right he _) _).trans_eq (by ring)

theorem finite_projection (b : HilbertBasis ι ℝ E) (p : Pred F H)
    (hw : Measurable w) (h2 : (∫⁻ z, ‖w z‖ₑ ^ (2:ℕ) ∂marks α) ≤ 2)
    (hi : ∀ i, Compensated D (field w (component b H i) r T) (c i))
    (hG : MeasurableSet[F r] G) (u : Finset ι) (t : ℝ≥0)
    {l : ℝ} (hl : 0 < l) :
    P (G ∩ {ω | ∃ s ≤ t, l^2 < ∑ i ∈ u, (c i s ω)^2}) ≤
      3200 * ∫⁻ ω in G, min 1
        (clock 2 r T (project b u H) ω / ENNReal.ofReal (l^2)) ∂P := by
  let g := fun i : u => field w (component b H i.val) r T
  let L := fun z => Real.sqrt (∑ i : u, (g i z)^2)
  have hz (i : u) (z : Ω × Point) (ht : z.2.1 ≤ r) : g i z = 0 :=
    indicator_of_notMem (fun (h : z.2.1 ∈ Ioc r T) => ht.not_gt h.1) _
  have hT (z : Ω × Point) (ht : T < z.2.1) : L z = 0 := by
    have hi0 (i : u) : g i z = 0 :=
      indicator_of_notMem (fun (h : z.2.1 ∈ Ioc r T) => ht.not_ge h.2) _
    simp [L, hi0]
  have hp : Pred F (project b u H) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact (PiLp.continuous_toLp 2 (fun _ : u => ℝ)).measurable.comp
      (Measurable.of_eval (fun i : u => component_pred b p i.val))
  have costL (ω : Ω) : spent α (fun z => L z / l) ω T ≤
      2 * (clock 2 r T (project b u H) ω / ENNReal.ofReal (l^2)) := by
    apply spent_squares (r := r) (T := T) hp hw h2 ω T hl
    intro q
    by_cases hq : q.1 ∈ Ioc r T
    · rw [indicator_of_mem hq]
      simp only [L,g,field,indicator_of_mem hq]
      exact norm_of_marks u (fun i => component b H i q.1 ω q.2.1)
        (project b u H q.1 ω q.2.1) (w q.2.2) (project_sq b u q.1 ω q.2.1)
    · simp [L, g, field, hq]
  have hsum := tail_proj_sum (fun i : u => hi i.val) hG hz t (half_pos hl)
  have he : (∫⁻ ω in G, min 1 (spent α (fun z => L z / (l/2)) ω t) ∂P) ≤
      8 * ∫⁻ ω in G, min 1 (clock 2 r T (project b u H) ω / ENNReal.ofReal (l^2)) ∂P := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [mul_min_of_nonneg _ _ zero_le, mul_one]
    refine le_min ((min_le_left ..).trans (by norm_num)) ?_
    refine (min_le_right ..).trans ((spent_half α L hT t ω l).trans ?_)
    exact (mul_le_mul_right (costL ω) 4).trans_eq (by ring)
  have ht := sign_events (P := P) (G := G) (fun i : u => c i.val) t hl
  have heq (s : ℝ≥0) (ω : Ω) : (∑ i : u, (c i.val s ω)^2) = ∑ i ∈ u, (c i s ω)^2 :=
    Finset.sum_finset_coe (fun i => (c i s ω)^2) u
  simp_rw [heq] at ht
  letI : DecidableEq (↥u) := fun a b => Classical.propDecidable (a = b)
  exact projection_bound (n:=Fintype.card (u → Bool)) Fintype.card_pos ht hsum he

variable [Countable ι] {M : ℝ≥0 → Ω → E}

def Atomic (b : HilbertBasis ι ℝ E) (D : MarkedPRM α P F)
    (w : ℝ → ℝ) (H : ℝ≥0 → Ω → ℝ → E) (T : ℝ≥0) (M : ℝ≥0 → Ω → E) : Prop :=
  Adapted F M ∧ (∀ ω, IsCadlag (fun t => M t ω)) ∧
  ∀ i, Compensated D (field w (component b H i) 0 T)
    (fun s ω => inner ℝ (b i) (M s ω))

theorem atomic_exists (b : HilbertBasis ι ℝ E) (D : MarkedPRM α P F)
    (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞)
    (hw : Measurable w) (h2 : (∫⁻ z, ‖w z‖ₑ ^ (2:ℕ) ∂marks α) ≤ 2) :
    ∃ M, Atomic b D w H T M := by
  have hc (i : ι) : LocalCost α P (field w (component b H i) 0 T) := by
    intro t
    filter_upwards [hf] with ω hω
    have hb := spent_squares (r := 0) (T := T) (g := field w (component b H i) 0 T)
      (show Pred F (component b H i) from component_pred b p i)
      hw h2 ω t (by norm_num : (0:ℝ) < 1) (by
        intro q
        by_cases hq : q.1 ∈ Ioc (0:ℝ≥0) T <;> simp [field, hq, eNorm_mul, mul_pow])
    simp only [div_one, one_pow, ENNReal.ofReal_one] at hb
    exact hb.trans_lt (ENNReal.mul_lt_top (by norm_num)
      ((clock_mono (by norm_num) (component_le b i) 0 T ω).trans_lt (lt_top_iff_ne_top.mpr hω)))
  choose c hi had _ hcad using fun i => (D.exists_compensated_iff
    (field_pred (show Pred F (component b H i) from component_pred b p i) hw 0 T)).mpr (hc i)
  have hu : MeasurableSet[F 0] (univ : Set Ω) := MeasurableSet.univ
  obtain ⟨M, hm, hc', he, _⟩ := lift_coords b p (by norm_num : (0:ℝ) < 2) hf c had hcad
    (C := 3200) (by norm_num) (L := fun l => ENNReal.ofReal (l^2)) (fun l hl => by positivity)
    (fun u t l hl => by simpa only [univ_inter, Measure.restrict_univ] using
      (finite_projection b p hw h2 hi hu u t hl))
  refine ⟨M, hm, hc', fun i => ?_⟩
  exact (IsIntegral.congr_path (hi i).isIntegral (he.mono fun ω hω t => (hω i t).symm)).compensated
    (hi i).predictable (hi i).localCost

theorem atomic_tail (j : Atomic b D w H T M) (p : Pred F H)
    (hw : Measurable w) (h2 : (∫⁻ z, ‖w z‖ₑ ^ (2:ℕ) ∂marks α) ≤ 2)
    (hG : MeasurableSet[F r] G) {l : ℝ} (hl : 0 < l) :
    P (G ∩ {ω | ENNReal.ofReal l < maximum r T M ω}) ≤
      3200 * ∫⁻ ω in G, min 1 (clock 2 r T H ω / ENNReal.ofReal (l^2)) ∂P := by
  let N := fun (s : ℝ≥0) ω => M s ω - M (min r s) ω
  let c := fun i t ω => inner ℝ (b i) (N t ω)
  have hi (i : ι) : Compensated D (field w (component b H i) r T) (c i) := by
    have he : (futureSet r univ).indicator (field w (component b H i) 0 T) =
        field w (component b H i) r T := by
      funext z
      by_cases ht : r < z.2.1
      · have h0 : 0 < z.2.1 := lt_of_le_of_lt bot_le ht
        by_cases hT : z.2.1 ≤ T <;> simp [futureSet, field, indicator, ht, h0, hT]
      · simp [futureSet, field, indicator, ht]
    have hi' := (j.2.2 i).after r
    rw [he] at hi'
    simpa only [c, N, inner_sub_right] using hi'
  have hN : maximum r T M = peak (size N) T := by
    rw [← maximum_after M r T]
    exact funext fun ω => by
      have hz : ∀ t ≤ r, N t ω = 0 := fun t ht => by simp [N, min_eq_right ht]
      change maximum r T N ω = _
      simp only [maximum, hz r le_rfl, sub_zero, peak, size]
      apply le_antisymm
      · exact iSup₂_le fun s hs => le_iSup₂_of_le _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) le_rfl
      · refine iSup₂_le fun s hs => ?_
        rcases le_total s r with h | h
        · simp [hz s h]
        · exact le_iSup₂_of_le (s:ℝ) ⟨h,hs⟩ (by simp)
  rw [hN]
  apply transfer_prob b (c := c) (ae_of_all _ fun _ _ _ => rfl) hl
  intro u
  refine (finite_projection b p hw h2 hi hG u T hl).trans (mul_le_mul_right ?_ _)
  exact lintegral_mono fun ω => min_le_min le_rfl
    (ENNReal.div_le_div_right (clock_mono (by norm_num) (project_le b u) r T ω) _)

theorem atomic_events (j : Atomic b D w H T M) (p : Pred F H)
    (hw : Measurable w) (h2 : (∫⁻ z, ‖w z‖ₑ ^ (2:ℕ) ∂marks α) ≤ 2)
    (hG : MeasurableSet[F r] G) :
    (∫⁻ ω in G, maximum r T M ω ^ (1:ℝ) ∂P) ≤
      ENNReal.ofReal (stableConst 3200 2 1) * ∫⁻ ω in G, clock 2 r T H ω ^ ((1:ℝ)/2) ∂P := by
  apply stable_tail (by norm_num : (1:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
    (maximum_meas j.1 j.2.1 r T) (p.clock 2 r T)
  intro l hl
  rw [Measure.restrict_apply' (F.le _ _ hG), inter_comm, Real.rpow_ofNat,
    ENNReal.ofReal_ofNat]
  simpa only [ENNReal.ofReal_ofNat] using atomic_tail j p hw h2 hG hl

theorem atomic_estimates (j : Atomic b D w H T M) (p : Pred F H)
    (hw : Measurable w) (h2 : (∫⁻ z, ‖w z‖ₑ ^ (2:ℕ) ∂marks α) ≤ 2) :
    Estimates P F M H T 2 1 (ENNReal.ofReal (stableConst 3200 2 1)) := by
  have hz : ∀ᵐ ω ∂P, ∀ t ≤ (0:ℝ≥0), M t ω = 0 := by
    apply zero_of_coords b (c := fun i s ω => inner ℝ (b i) (M s ω))
      (ae_of_all _ fun _ _ _ => rfl)
    intro i
    let g := field w (component b H i) 0 T
    have hh : (futureSet 0 univ).indicator g = g := by
      funext z
      by_cases ht : 0 < z.2.1 <;> simp [field, g, futureSet, indicator, ht]
    have he := (j.2.2 i).after 0
    rw [hh] at he
    filter_upwards [(j.2.2 i).unique he] with ω hω t ht
    simpa only [min_eq_right ht, sub_self] using hω t
  refine estimates_of_tests (hz.mono fun ω hω => hω 0 le_rfl) ?_
  exact fun _ _ _ hG => atomic_events j p hw h2 hG

theorem selected_marks (b : HilbertBasis ι ℝ E) (D : MarkedPRM α P F)
    (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞)
    {n : ℕ} (hn : 0 < n) {A : Set ℝ} (hA : MeasurableSet A)
    (hν : marks α A = 2 * (n:ℝ≥0∞)^2) :
    ∃ M, Atomic b D (A.indicator (fun _ => (n:ℝ)⁻¹)) H T M ∧
      Estimates P F M H T 2 1 (ENNReal.ofReal (stableConst 3200 2 1)) := by
  have hw : Measurable (A.indicator (fun _ => (n:ℝ)⁻¹)) := measurable_const.indicator hA
  have h2 := (mark_square α hn hA hν).le
  obtain ⟨M, j⟩ := atomic_exists b D p hf hw h2
  exact ⟨M, j, atomic_estimates j p hw h2⟩

open SHEClosed.Actual.Limit in
theorem atomic_layer (b : HilbertBasis ι ℝ E) (D : MarkedPRM α P F)
    (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞)
    {n : ℕ} (hn : 0 < n) :
    ∃ M, Atomic b D (weight (atomic α hn)) H T M ∧
      Estimates P F M H T 2 1 (ENNReal.ofReal (stableConst 3200 2 1)) := by
  have hν : marks α (Ioi (threshold α n)) = 2 * (n:ℝ≥0∞)^2 := by
    rw [threshold_mass α hn, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  simpa only [weight, atomic, one_div] using selected_marks b D p hf hn measurableSet_Ioi hν

end SHEG14.Noise
