import Unified.DotTakeover.EarlyWindowGeometry
import Unified.DotTakeover.EarlyWindowRate
import Unified.DotTakeover.EarlyEntropyReplay

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow
open SHEUnified.G20Exact.Entropy (Time terminal H)

def sampleTimes : Set ℝ := Icc (5/4:ℝ) (3/2)
def clampTime (t : ℝ) : Time := ⟨max 0 (min 2 t),le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_val {t : ℝ} (ht : t ∈ Icc (0:ℝ) 2) : (clampTime t).val = t := by
  simp [clampTime,min_eq_right ht.2,max_eq_right ht.1]

theorem clamp_mono : Monotone clampTime := fun x y h =>
  max_le_max le_rfl (min_le_min le_rfl h)

def readTime (h u : ℝ) (N j : ℕ) (t : ℝ) : Time := clampTime (t-h+u-scale N j)

theorem scale_bounded (N j : ℕ) : 0 ≤ scale N j ∧ scale N j ≤ 1/2 := by
  unfold scale
  split
  · exact ⟨(dyad_pos _).le,dyad_le_half _⟩
  · norm_num

theorem readTime_val {h u t : ℝ} (hu : 0 < u) (huh : u ≤ h) (hh : h ≤ 1/4)
    (ht : t ∈ sampleTimes) (N j : ℕ) : (readTime h u N j t).val = t-h+u-scale N j := by
  apply clamp_val
  have hb := scale_bounded N j
  exact ⟨by linarith [ht.1,hb.2],by linarith [ht.2,hb.1]⟩

theorem readTime_next {h u t : ℝ} (hu : 0 < u) (huh : u ≤ h) (hh : h ≤ 1/4)
    (ht : t ∈ sampleTimes) {N j : ℕ} (hj : j ≤ N) :
    readTime h u N j t < readTime h u N (j+1) t := by
  change (readTime h u N j t).val < (readTime h u N (j+1) t).val
  rw [readTime_val hu huh hh ht,readTime_val hu huh hh ht]
  linarith [scale_next_lt hj]

def integratedRead {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (A : ℕ → ℝ → Ω → ℝ) (j : ℕ) : ℝ :=
  ∫ t in sampleTimes, ∫ w, A j t w ∂Q

/-- Conditional read properties for the finite deterministic halving chain.
These are the tower and ordinary-start bound for a single terminal observable,
not an entropy estimate. -/
structure Reads {Ω : Type*} [m : MeasurableSpace Ω] (P Q : Measure Ω)
    (F : Filtration Time m) (A : ℕ → ℝ → Ω → ℝ) (h u σ C : ℝ) (N : ℕ) : Prop where
  measurable : ∀ j ≤ N+1, ∀ t ∈ sampleTimes, Measurable[F (readTime h u N j t)] (A j t)
  bound : ∀ j ≤ N+1, ∀ t ∈ sampleTimes, ∀ᵐ w ∂P, 0 ≤ A j t w ∧ A j t w ≤ cap C u σ N j
  tower : ∀ j ≤ N, ∀ t ∈ sampleTimes,
    A j t =ᵐ[P] P[A (j+1) t | F (readTime h u N j t)]
  readMeas : ∀ j ≤ N+1, Measurable (fun t => ∫ w, A j t w ∂Q)

theorem tilted_probability {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration Time m} {D : Time → Ω → ℝ} (mart : Martingale D F P)
    (nn : ∀ r, 0 ≤ᵐ[P] D r) (mean : ∀ r, (∫ w, D r w ∂P) = 1)
    (law : Q = P.withDensity (fun w => ENNReal.ofReal (D terminal w))) : IsProbabilityMeasure Q := by
  refine ⟨?_⟩
  rw [law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (mart.integrable terminal) (nn terminal),mean terminal,ENNReal.ofReal_one]

/-- Actual accepted conditional entropy recurrence applied to each deterministic
time pair, integrated over the original sample-time interval. The stopped
martingale and entropy data are those of low-entropy. -/
theorem integrated_entropy_steps {Ω : Type*} [m : MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m} {D : Time → Ω → ℝ}
    (mart : Martingale D F P) (nn : ∀ r, 0 ≤ᵐ[P] D r) (mean : ∀ r, (∫ w, D r w ∂P) = 1)
    (law : Q = P.withDensity (fun w => ENNReal.ofReal (D terminal w)))
    (entropy : ∀ r, Integrable (fun w => D r w*Real.log (D r w)) P)
    {B : ℝ} (hB : 0 ≤ B) (Hmono : Monotone (fun r => H P (D r)))
    (H0 : ∀ r, 0 ≤ H P (D r)) (HB : H P (D terminal) ≤ B)
    {h u σ ζ C : ℝ} (hu : 0 < u) (huh : u ≤ h) (hh : h ≤ 1/4)
    (hσ : 0 < σ) (hζ : 0 < ζ) (hC : 1 ≤ C) {N : ℕ} (hN : dyad N < 2*u)
    {A : ℕ → ℝ → Ω → ℝ} (read : Reads P Q F A h u σ C N) :
    (∀ j ≤ N+1, 0 ≤ integratedRead Q A j) ∧
    integratedRead Q A 0 ≤ C*2^σ*u^σ ∧
    ∀ j ≤ N, integratedRead Q A (j+1) ≤ (1+(dyad j)^ζ)*integratedRead Q A j+
      C*2^σ*B*u^σ*(dyad j)^(1-σ-ζ) := by
  letI : IsProbabilityMeasure Q := tilted_probability mart nn mean law
  have ac : Q ≪ P := by rw [law]; exact withDensity_absolutelyContinuous _ _
  let Λ := volume.restrict sampleTimes
  have hΛ : Λ univ = ENNReal.ofReal (1/4:ℝ) := by
    dsimp [Λ,sampleTimes]
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc]
    norm_num
  letI : IsFiniteMeasure Λ := ⟨by rw [hΛ]; exact ENNReal.ofReal_lt_top⟩
  let G := fun j t => ∫ w, A j t w ∂Q
  have hG (j : ℕ) (hj : j ≤ N+1) (t : ℝ) (ht : t ∈ sampleTimes) :
      0 ≤ G j t ∧ G j t ≤ cap C u σ N j := by
    have hQa : ∀ᵐ w ∂Q, 0 ≤ A j t w ∧ A j t w ≤ cap C u σ N j :=
      ae_iff.mpr (ac (ae_iff.mp (read.bound j hj t ht)))
    have hm := (read.measurable j hj t ht).mono (F.le _) le_rfl
    have iA : Integrable (A j t) Q := (integrable_const (cap C u σ N j)).mono' hm.aestronglyMeasurable
      (hQa.mono fun _ hw => by rw [Real.norm_of_nonneg hw.1]; exact hw.2)
    exact ⟨integral_nonneg_of_ae (hQa.mono fun _ e => e.1),
      (integral_mono_ae iA (integrable_const _) (hQa.mono fun _ e => e.2)).trans_eq (by rw [integral_const,probReal_univ,one_smul])⟩
  have iG (j : ℕ) (hj : j ≤ N+1) : Integrable (G j) Λ := by
    apply (integrable_const (cap C u σ N j)).mono' (read.readMeas j hj).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (hG j hj t ht).1]
    exact (hG j hj t ht).2
  have low (j : ℕ) (hj : j ≤ N+1) : 0 ≤ integratedRead Q A j := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hG j hj t ht).1
  have initial : integratedRead Q A 0 ≤ C*2^σ*u^σ := by
    have he := integral_mono_ae (iG 0 (Nat.zero_le _)) (integrable_const (cap C u σ N 0)) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hG 0 (Nat.zero_le _) t ht).2)
    rw [integral_const,Measure.real,hΛ,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul] at he
    have hc0 : cap C u σ N 0 = C*2^σ*u^σ := by
      simp only [cap,if_pos (Nat.zero_le _),dyad,zero_add,pow_one]
      rw [show u/(1/2:ℝ) = 2*u by ring,Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hu.le]
      ring
    change integratedRead Q A 0 ≤ _ at he
    rw [hc0] at he
    exact he.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
  refine ⟨low,initial,?_⟩
  intro j hj
  let w := dyad j
  let δ := w^ζ
  let a := -h+u-scale N j
  let d := scale N j-scale N (j+1)
  let U := cap C u σ N (j+1)
  let Hreal := fun t : ℝ => H P (D (clampTime t))
  have hw : 0 < w := dyad_pos _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hw.le ((dyad_le_half j).trans (by norm_num)) hζ.le
  have hd : 0 ≤ d := sub_nonneg.mpr (scale_next_lt hj).le
  have hU : 0 < U := cap_pos hC hu _ _
  have hmH : Monotone Hreal := Hmono.comp clamp_mono
  have hH0 t : 0 ≤ Hreal t := H0 _
  have hHB t : Hreal t ≤ B := (Hmono (show clampTime t ≤ terminal from (clampTime t).property.2)).trans HB
  let e := fun t => Hreal (t+a+d)-Hreal (t+a)
  have me : Measurable e := (hmH.measurable.comp (by fun_prop)).sub (hmH.measurable.comp (by fun_prop))
  have hne t : 0 ≤ e t := sub_nonneg.mpr (hmH (by linarith))
  have hbe t : e t ≤ B := by dsimp [e]; linarith [hHB (t+a+d),hH0 (t+a)]
  have ie : Integrable e Λ := (integrable_const B).mono' me.aestronglyMeasurable (ae_of_all _ fun t => by
    rw [Real.norm_of_nonneg (hne t)]; exact hbe t)
  have step : ∀ᵐ t ∂Λ, G (j+1) t ≤ (1+δ)*G j t+(U/δ)*e t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hRec := (SHEUnified.G20Exact.Entropy.original (Q:=Q) (A:=A (j+1) t) (B:=A j t)
      mart nn mean law entropy (readTime_next hu huh hh ht hj)
      (read.measurable (j+1) (Nat.succ_le_succ hj) t ht)
      (read.bound (j+1) (Nat.succ_le_succ hj) t ht) (read.tower j hj t ht) hU hδ hδ1).2
    change G (j+1) t ≤ (1+δ)*G j t+(U/δ)*(H P (D (readTime h u N (j+1) t))-H P (D (readTime h u N j t))) at hRec
    have heq : e t = H P (D (readTime h u N (j+1) t))-H P (D (readTime h u N j t)) := by
      dsimp [e,Hreal,readTime,a,d]
      congr 3 <;> ring
    rw [heq]
    exact hRec
  have hi := integral_mono_ae (iG _ (Nat.succ_le_succ hj))
    (((iG _ (Nat.le_succ_of_le hj)).const_mul (1+δ)).add (ie.const_mul (U/δ))) step
  simp only [Pi.add_apply] at hi
  rw [integral_add ((iG _ (Nat.le_succ_of_le hj)).const_mul (1+δ)) (ie.const_mul (U/δ)),
    integral_const_mul,integral_const_mul] at hi
  have htranslate : (∫ t, e t ∂Λ) ≤ B*d := entropy_translate hmH hH0 hHB hd
  have hi' := hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left htranslate (div_nonneg hU.le hδ.le)))
  change integratedRead Q A (j+1) ≤ (1+δ)*integratedRead Q A j+(U/δ)*(B*d) at hi'
  rw [← mul_assoc] at hi'
  exact hi'.trans (add_le_add le_rfl (source_coefficient hu hσ hζ hC hB hj hN))

end Unified.DotTakeover.EarlyWindow
#print axioms Unified.DotTakeover.EarlyWindow.readTime_next
#print axioms Unified.DotTakeover.EarlyWindow.integrated_entropy_steps
