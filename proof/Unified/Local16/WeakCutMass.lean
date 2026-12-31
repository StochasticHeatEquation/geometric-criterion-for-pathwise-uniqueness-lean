import Unified.Local16.Ordered
import Unified.Local16.Sublinear
import Unified.Local16.WeakCutWhiteBase
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! Cut-mass moment reduction. The moment inequality for the two stopped
noise terms is separated from the deterministic interpolation and the
conditioning on an arbitrary F_r event. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Local16 Unified.Couple SHEClosed.Weighted
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.Group11.WeakCut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {μ ν : FiniteMeasure ℝ} {α γ q B ξ : ℝ} {r t : ℝ≥0} {A : Set ℝ}

def band (r t : ℝ≥0) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (r:ℝ) (t:ℝ))).prod volume

def d (u v : Paths.Field Ω) (ω : Ω) (z : ℝ × ℝ) :=
  ENNReal.ofReal ((u z.1.toNNReal ω z.2 : ℝ) - v z.1.toNNReal ω z.2)

def peak (X Y : Paths.Process Ω) (r t : ℝ≥0) (ω : Ω) :=
  ⨆ s ∈ Icc r t, ENNReal.ofReal (massDifference X Y ω s)

def size (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (r t : ℝ≥0) (ω : Ω) :=
  peak X Y r t ω + (∫⁻ z, d u v ω z ^ (2:ℝ) ∂band r t) ^ (1/2:ℝ)

def cost (u v : Paths.Field Ω) (A : Set ℝ) (ξ γ α : ℝ) (r t : ℝ≥0) (ω : Ω) :=
  ∫⁻ s in Ioc (r:ℝ) (t:ℝ), ∫⁻ y, ENNReal.ofReal |regularGap A ξ γ u v ω s.toNNReal y| ^ α

lemma d_meas (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) (ω : Ω) :
    Measurable (d u v ω) := by
  have hm (w : Paths.Field Ω) (hw : Paths.PredictableField F.predictable w) :
      Measurable (fun z : ℝ × ℝ => (w z.1.toNNReal ω z.2 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp ((field_measurable F hw).comp
      (measurable_const.prodMk measurable_id))
  exact ((hm u hu).sub (hm v hv)).ennreal_ofReal

/-- This estimate does not contain the Lipschitz constant ξ^(γ-1). -/
lemma gap (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) {ω : Ω} {s y : ℝ}
    (ho : v s.toNNReal ω y ≤ u s.toNNReal ω y) :
    ENNReal.ofReal |regularGap A ξ γ u v ω s.toNNReal y| ≤ d u v ω (s,y)^γ := by
  have h := NNReal.coe_le_coe.mpr ho
  have hp := (shifted_increment A y hξ hg hg' h).1
  unfold regularGap d
  rw [abs_of_nonneg hp, ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr h) hg]
  apply ENNReal.ofReal_le_ofReal
  by_cases hy : y ∈ A
  · simp only [shifted,indicator_of_mem hy,max_eq_right (NNReal.coe_nonneg _)]
    have h0 := Real.rpow_add_le_add_rpow (sub_nonneg.mpr h)
      (add_nonneg (NNReal.coe_nonneg (v s.toNNReal ω y)) hξ.le) hg hg'
    rw [← add_assoc,sub_add_cancel] at h0
    linarith
  simp only [shifted,indicator_of_notMem hy,sub_zero]
  exact Real.rpow_nonneg (sub_nonneg.mpr h) _

def Slices (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (ω : Ω) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
    (∀ᵐ y ∂volume, v s.toNNReal ω y ≤ u s.toNNReal ω y) ∧
    (∫⁻ y, d u v ω (s,y)) = ENNReal.ofReal (massDifference X Y ω s.toNNReal)

theorem slices (hx : Paths.WeakData P F α μ X u) (hy : Paths.WeakData P F α ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ s, (Y s ω : Measure ℝ) ≤ (X s ω : Measure ℝ)) :
    ∀ᵐ ω ∂P, Slices X Y u v ω := by
  filter_upwards [hx.cadlag,hy.cadlag,Measure.ae_ae_of_ae_prod hx.leftDensity,
    Measure.ae_ae_of_ae_prod hy.leftDensity,ho] with ω hX hY hu hv hw
  unfold Slices
  filter_upwards [hu,hv,ae_restrict_of_ae (Mild.current_eq_left hX),
    ae_restrict_of_ae (Mild.current_eq_left hY)] with s hs hs' h₁ h₂
  have ex : (X s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (u s.toNNReal ω) :=
    (congrArg FiniteMeasure.toMeasure h₁).trans hs
  have ey : (Y s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (v s.toNNReal ω) :=
    (congrArg FiniteMeasure.toMeasure h₂).trans hs'
  have h : Paths.densityMeasure (v s.toNNReal ω) ≤ Paths.densityMeasure (u s.toNNReal ω) := by
    rw [← ex,← ey]
    exact hw _
  have hm : Measurable (fun y => (v s.toNNReal ω y : ℝ≥0∞)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hv' : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := hy.predictable
    exact (hv'.comp (measurable_prodMk_left (x:=(s.toNNReal,ω)))).coe_nnreal_ennreal
  have hle : (fun y => (v s.toNNReal ω y : ℝ≥0∞)) ≤ᵐ[volume]
      (fun y => (u s.toNNReal ω y : ℝ≥0∞)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm fun E hE _ => ?_
    simpa only [Paths.densityMeasure,withDensity_apply _ hE] using h E
  have idU : (∫⁻ y, (u s.toNNReal ω y : ℝ≥0∞)) = ((X s.toNNReal ω).mass : ℝ≥0∞) := by
    rw [FiniteMeasure.ennreal_mass,ex,Paths.densityMeasure,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  have idV : (∫⁻ y, (v s.toNNReal ω y : ℝ≥0∞)) = ((Y s.toNNReal ω).mass : ℝ≥0∞) := by
    rw [FiniteMeasure.ennreal_mass,ey,Paths.densityMeasure,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  refine ⟨hle.mono fun _ h' => ENNReal.coe_le_coe.mp h',?_⟩
  simp only [d,massDifference,ENNReal.ofReal_sub _ (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal]
  rw [lintegral_sub hm (by rw [idV]; exact ENNReal.coe_ne_top) hle,idU,idV]

lemma mass_band {ω : Ω} (hs : Slices X Y u v ω) (hd : Measurable (d u v ω))
    (ht : t ≤ 2) : (∫⁻ z, d u v ω z ∂band r t) ≤ 2 * peak X Y r t ω := by
  have sub : Ioc (r:ℝ) (t:ℝ) ⊆ Ioi (0:ℝ) := fun _ h => r.2.trans_lt h.1
  rw [band,lintegral_prod _ hd.aemeasurable]
  refine le_trans (b:=∫⁻ _s in Ioc (r:ℝ) (t:ℝ), peak X Y r t ω) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hs,
      ae_restrict_mem measurableSet_Ioc] with s hw he
    rw [hw.2]
    exact le_iSup₂_of_le s.toNNReal ⟨by
      rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (r.2.trans he.1.le)]
      exact he.1.le,Real.toNNReal_le_iff_le_coe.mpr he.2⟩ le_rfl
  rw [setLIntegral_const,Real.volume_Ioc,mul_comm]
  apply mul_le_mul_left
  have ht' : (t:ℝ) ≤ 2 := by exact_mod_cast ht
  exact (ENNReal.ofReal_le_ofReal ((sub_le_self _ r.2).trans ht')).trans (by norm_num)

def factor (α γ q : ℝ) := ((2:ℝ≥0∞)^(2-α*γ))^(q/α)

lemma interpolation {D : ℝ × ℝ → ℝ≥0∞} {R : ℝ≥0∞}
    (hd : Measurable D) (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) (hq : 0 < q)
    (h1 : (∫⁻ z, D z ∂band r t) ≤ 2 * R)
    (h2 : (∫⁻ z, D z ^ (2:ℝ) ∂band r t) ≤ R ^ (2:ℝ)) :
    (∫⁻ z, D z ^ (α*γ) ∂band r t) ^ (q/α) ≤ factor α γ q * (R^q)^γ := by
  have ha0 := zero_lt_one.trans ha
  have hj : 1 ≤ α*γ := by rw [mul_comm]; exact (div_le_iff₀ ha0).mp hg
  have hj' : α*γ < 2 := (mul_lt_of_lt_one_right ha0 hg').trans_le ha'
  have hp := sub_pos.mpr hj'
  have he := sub_nonneg.mpr hj
  have hD (z) : D z ^ (α*γ) = D z ^ (2-α*γ) * (D z ^ (2:ℝ)) ^ (α*γ-1) := by
    rw [← ENNReal.rpow_mul,← ENNReal.rpow_add_of_nonneg _ _ hp.le (by positivity)]
    ring_nf
  have hu : (∫⁻ z, D z ^ (α*γ) ∂band r t) ≤ (2:ℝ≥0∞)^(2-α*γ) * R^(α*γ) := by
    simp_rw [hD]
    apply (SHEClosed.Actual.Tight.product_powers (band r t) hd (hd.pow_const (2:ℝ))
      hp he (by ring)).trans
    refine (mul_le_mul' (ENNReal.rpow_le_rpow h1 hp.le) (ENNReal.rpow_le_rpow h2 he)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,mul_assoc,← ENNReal.rpow_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ hp.le (by positivity)]
    ring_nf
  apply (ENNReal.rpow_le_rpow hu (div_pos hq ha0).le).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos hq ha0).le,← ENNReal.rpow_mul (x:=R),
    ← ENNReal.rpow_mul (x:=R),show α*γ*(q/α)=q*γ by field_simp]
  rfl

theorem cost_le {ω : Ω}
    (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1)
    (hq : 0 < q) (hs : Slices X Y u v ω) (hd : Measurable (d u v ω)) (ht : t ≤ 2) :
    cost u v A ξ γ α r t ω ^ (q/α) ≤
      factor α γ q * (size X Y u v r t ω ^ q)^γ := by
  have ha0 := zero_lt_one.trans ha
  have hg0 := (one_div_pos.mpr ha0).le.trans hg
  have sub : Ioc (r:ℝ) (t:ℝ) ⊆ Ioi (0:ℝ) := fun _ h => r.2.trans_lt h.1
  have he : cost u v A ξ γ α r t ω ≤ ∫⁻ z, d u v ω z ^ (α*γ) ∂band r t := by
    rw [band,lintegral_prod _ (hd.pow_const _).aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hs] with s h
    apply lintegral_mono_ae
    filter_upwards [h.1] with y hy
    rw [mul_comm α γ, ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow (gap hξ hg0 hg'.le hy) ha0.le
  apply (ENNReal.rpow_le_rpow he (div_pos hq ha0).le).trans
  apply interpolation hd ha ha' hg hg' hq
  · exact (mass_band hs hd ht).trans (mul_le_mul_right le_self_add _)
  · unfold size
    refine le_trans ?_ (ENNReal.rpow_le_rpow le_add_self (by norm_num : (0:ℝ) ≤ 2))
    rw [← ENNReal.rpow_mul,show (1/2:ℝ)*2 = 1 by norm_num, ENNReal.rpow_one]

def cap (X Y : Paths.Process Ω) (r : ℝ≥0) (B : ℝ) :=
  {ω | massDifference X Y ω r ≤ B}

def target (X Y : Paths.Process Ω) (r : ℝ≥0) (q : ℝ) (ω : Ω) :=
  ⨆ s ∈ Icc r (2:ℝ≥0), ENNReal.ofReal (massDifference X Y ω s)^q

/-- Stopped noise interface. K is the deterministic contribution of the
two initial-data terms, L is the maximum/convolution constant. The
stopping level may depend on the initial event. The localized clock
moment is required finite, with no bound uniform in n. -/
def Inputs (P : Measure Ω) (F : Filtration ℝ≥0 m) (X Y : Paths.Process Ω)
    (u v : Paths.Field Ω) (A : Set ℝ) (ξ α γ q B : ℝ) (r : ℝ≥0) (K L : ℝ≥0∞) : Prop :=
  ∀ E : Set Ω, MeasurableSet[F r] E → E ⊆ cap X Y r B → P E ≠ 0 →
    ∃ (τ : ℕ → Ω → ℝ≥0) (N : ℕ → Ω → ℝ≥0∞),
      (∀ᵐ ω ∂P[|E], ∀ᶠ n in atTop, τ n ω = 2) ∧
      ∀ n, let R := fun ω => size X Y u v r (τ n ω) ω
           let H := fun ω => cost u v A ξ γ α r (τ n ω) ω ^ (q/α)
           (∀ ω, τ n ω ∈ Icc r 2) ∧ Measurable R ∧
            (∀ᵐ ω ∂P[|E], R ω ≤ K + N n ω) ∧
            (∫⁻ ω, H ω ∂P[|E]) < ∞ ∧
            (∫⁻ ω, N n ω ^ q ∂P[|E]) ≤ L * (∫⁻ ω, H ω ∂P[|E])

def bound (K L : ℝ≥0∞) (α γ q : ℝ) :=
  2 * ((2:ℝ≥0∞)^q * K^q) +
    Single.allowance (2 * ((2:ℝ≥0∞)^q * (L * factor α γ q))) γ

theorem bound_finite {K L : ℝ≥0∞} (hK : K ≠ ∞) (hL : L ≠ ∞)
    (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1) (hq : 0 < q) :
    bound K L α γ q < ∞ := by
  have hp := zero_lt_one.trans ha
  have hj := sub_nonneg.mpr ((mul_lt_of_lt_one_right hp hg').le.trans ha')
  have hg0 := (one_div_pos.mpr hp).le.trans hg
  have ht := div_pos hq hp
  unfold bound factor
  apply lt_top_iff_ne_top.mpr
  rw [ENNReal.add_ne_top]
  exact ⟨by finiteness,Single.allowance_finite (by finiteness) hg0 hg'⟩

theorem localized {Q : Measure Ω} [IsProbabilityMeasure Q] {N H R : Ω → ℝ≥0∞}
    {K L D : ℝ≥0∞} (hK : K ≠ ∞) (hL : L ≠ ∞) (hD : D ≠ ∞)
    (hg : 0 ≤ γ) (hg' : γ < 1) (hq : 0 < q)
    (hR : ∀ᵐ ω ∂Q, R ω ≤ K + N ω) (hfin : (∫⁻ ω, H ω ∂Q) < ∞)
    (hN : (∫⁻ ω, N ω ^ q ∂Q) ≤ L * ∫⁻ ω, H ω ∂Q)
    (hH : ∀ᵐ ω ∂Q, H ω ≤ D * (R ω ^ q)^γ) :
    (∫⁻ ω, R ω ^ q ∂Q) ≤ 2 * ((2:ℝ≥0∞)^q * K^q) +
      Single.allowance (2 * ((2:ℝ≥0∞)^q * (L * D))) γ := by
  have hn : (2:ℝ≥0∞)^q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofNat_ne_top
  have he : (∫⁻ ω, R ω ^ q ∂Q) ≤
      (2:ℝ≥0∞)^q * (K^q + L * ∫⁻ ω, H ω ∂Q) := by
    refine le_trans (b:=∫⁻ ω, (2:ℝ≥0∞)^q * (K^q + N ω ^ q) ∂Q) (lintegral_mono_ae ?_) ?_
    · filter_upwards [hR] with ω hw
      exact (ENNReal.rpow_le_rpow hw hq.le).trans
        (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hq.le)
    rw [lintegral_const_mul' _ _ hn,lintegral_add_left measurable_const,
      lintegral_const,measure_univ,mul_one]
    exact mul_le_mul_right (add_le_add le_rfl hN) _
  have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top hn
    (ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg hq.le hK,
      ENNReal.mul_ne_top hL hfin.ne⟩)) he
  refine Single.absorb (ENNReal.mul_ne_top hn (ENNReal.mul_ne_top hL hD)) hg hg' hf ?_
  have hc := lintegral_mono_ae hH
  rw [lintegral_const_mul' _ _ hD] at hc
  apply he.trans
  rw [mul_add,mul_assoc ((2:ℝ≥0∞)^q) (L*D),mul_assoc L]
  exact add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right hc _) _)

variable [IsProbabilityMeasure P] {K L : ℝ≥0∞}

theorem event (hx : Paths.WeakData P F α μ X u) (hy : Paths.WeakData P F α ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ s, (Y s ω : Measure ℝ) ≤ (X s ω : Measure ℝ))
    (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1)
    (hq : 1 < q) (hK : K ≠ ∞) (hL : L ≠ ∞)
    (h : Inputs P F X Y u v A ξ α γ q B r K L)
    {E : Set Ω} (hE : MeasurableSet[F r] E) (hB : E ⊆ cap X Y r B) :
    (∫⁻ ω in E, target X Y r q ω ∂P) ≤ bound K L α γ q * P E := by
  by_cases he : P E = 0
  · rw [Measure.restrict_eq_zero.mpr he,lintegral_zero_measure]
    exact zero_le
  have : IsProbabilityMeasure P[|E] := cond_isProbabilityMeasure he
  have ac : P[|E] ≪ P := cond_absolutelyContinuous
  obtain ⟨τ,N,hcov,hτ⟩ := h E hE hB he
  let R := fun n ω => size X Y u v r (τ n ω) ω
  have hp := zero_lt_one.trans ha
  have hq0 := zero_lt_one.trans hq
  have hj := sub_nonneg.mpr ((mul_lt_of_lt_one_right hp hg').le.trans ha')
  have hD : factor α γ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (div_pos hq0 hp).le
    (ENNReal.rpow_ne_top_of_nonneg hj ENNReal.ofNat_ne_top)
  have hb (n) : (∫⁻ ω, R n ω ^ q ∂P[|E]) ≤ bound K L α γ q := by
    obtain ⟨hstop,_,hR,hfin,hN⟩ := hτ n
    refine localized hK hL hD ((one_div_pos.mpr hp).le.trans hg) hg' hq0 hR hfin hN ?_
    filter_upwards [ac.ae_le (slices hx hy ho)] with ω hw
    exact cost_le hξ ha ha' hg hg' hq0 hw (d_meas hx.predictable hy.predictable ω) (hstop ω).2
  have hf : (∫⁻ ω, target X Y r q ω ∂P[|E]) ≤ bound K L α γ q := by
    have hm (n : ℕ) : Measurable (fun ω => R n ω ^ q) := (hτ n).2.1.pow_const _
    refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u:=atTop) hm).trans
      (Filter.liminf_le_of_frequently_le' (f:=atTop)
        (u:=fun n : ℕ => ∫⁻ ω, R n ω ^ q ∂P[|E])
        (Eventually.of_forall hb).frequently))
    filter_upwards [hcov] with ω hw
    have e : Tendsto (fun n => R n ω ^ q) atTop (𝓝 (size X Y u v r 2 ω ^ q)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hw] with n hn
      exact congrArg (fun t : ℝ≥0 => size X Y u v r t ω ^ q) hn.symm
    change target X Y r q ω ≤ Filter.liminf (fun n => R n ω ^ q) atTop
    rw [e.liminf_eq]
    refine iSup_le fun s => iSup_le fun hs => ENNReal.rpow_le_rpow ?_ hq0.le
    exact le_trans (le_iSup₂_of_le s hs le_rfl : _ ≤ peak X Y r 2 ω) le_self_add
  rw [ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul,← ENNReal.div_eq_inv_mul] at hf
  exact (ENNReal.div_le_iff he (measure_ne_top _ _)).mp hf

theorem conditional (hx : Paths.WeakData P F α μ X u) (hy : Paths.WeakData P F α ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ s, (Y s ω : Measure ℝ) ≤ (X s ω : Measure ℝ))
    (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1)
    (hq : 1 < q) (hK : K ≠ ∞) (hL : L ≠ ∞)
    (h : Inputs P F X Y u v A ξ α γ q B r K L) :
    ∀ᵐ ω ∂P, massDifference X Y ω r ≤ B →
      condLExp (F r) P (target X Y r q) ω ≤ bound K L α γ q := by
  have hc : MeasurableSet[F r] (cap X Y r B) :=
    measurableSet_le ((Clock.measurable_mass.comp (hx.adapted r)).sub
      (Clock.measurable_mass.comp (hy.adapted r))) measurable_const
  let U := condLExp (F r) P (target X Y r q)
  have hu : Measurable[F r] U := measurable_condLExp _ _ _
  have he : (cap X Y r B).indicator U ≤ᵐ[P.trim (F.le r)] fun _ => bound K L α γ q := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hu.indicator hc)
    intro E hE _
    rw [setLIntegral_indicator hc, setLIntegral_const,trim_measurableSet_eq (F.le r) hE]
    unfold U
    rw [setLIntegral_condLExp_trim (F.le r) P _ (hc.inter hE)]
    exact (event hx hy ho hξ ha ha' hg hg' hq hK hL h (hc.inter hE)
      inter_subset_left).trans (mul_le_mul_right (measure_mono inter_subset_right) _)
  filter_upwards [ae_le_of_ae_le_trim he] with ω hw hω
  simpa only [indicator_of_mem (show ω ∈ cap X Y r B from hω)] using hw

/-- The hypothesis under each universal quantifier is exactly the
local noise estimate. Neither the resulting constant nor the cap on
the mass difference involves either starting measure or ξ. -/
theorem uniform (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hq : q ∈ Ioo 1 α) (_hB : 1 ≤ B) (hK : K ≠ ∞) (hL : L ≠ ∞) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
      {μ ν : FiniteMeasure ℝ} {A : Set ℝ} {ξ : ℝ} {r : ℝ≥0}, r ≤ 2 → 0 < ξ →
      Paths.WeakData P F α μ X u → Paths.WeakData P F α ν Y v →
      (∀ᵐ ω ∂P, ∀ s, (Y s ω : Measure ℝ) ≤ (X s ω : Measure ℝ)) →
      Inputs P F X Y u v A ξ α γ q B r K L →
      ∀ᵐ ω ∂P, massDifference X Y ω r ≤ B →
        condLExp (F r) P (target X Y r q) ω ≤ C := by
  refine ⟨_,bound_finite hK hL ha ha' hg.1 hg.2 (zero_lt_one.trans hq.1),?_⟩
  intro Ω m P _ F X Y u v μ ν A ξ r _ hξ hx hy ho h
  exact conditional hx hy ho hξ ha ha' hg.1 hg.2 hq.1 hK hL h

end SHEUnified.Group11.WeakCut
