import Unified.Theory12.Energy
import Unified.Theory12.Common
import SheTheorem.PredictableRead

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

def markWeight (b : ℝ × ℝ → ℝ) (f : Ω × Stable.Point → ℝ) (z : Ω × Stable.Point) :=
  b (z.2.1, z.2.2.1) * f z

def whiteWeight (b : ℝ × ℝ → ℝ) (f : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  b (s, y) * f s ω y

theorem mark_pred {b : ℝ × ℝ → ℝ} (hb : Measurable b)
    {f : Ω × Stable.Point → ℝ} (h : Stable.MarkedPredictable F f) :
    Stable.MarkedPredictable F (markWeight b f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => (p.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (Picard.predictable_time (F := F))
  exact (hb.comp ((ht.comp measurable_fst).prodMk measurable_snd.fst)).mul h

theorem white_pred {b : ℝ × ℝ → ℝ} (hb : Measurable b)
    {f : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F f) :
    PredictableField F (whiteWeight b f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => (p.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (Picard.predictable_time (F := F))
  exact (hb.comp ((ht.comp measurable_fst).prodMk measurable_snd)).mul h

omit m in
theorem white_extend (b : ℝ × ℝ → ℝ) (f : ℝ≥0 → Ω → ℝ → ℝ) (z : ℝ × Ω × ℝ) :
    zeroExtendField (whiteWeight b f) z = b (z.1,z.2.2) * zeroExtendField f z := by
  unfold zeroExtendField whiteWeight
  split
  · next h => rw [Real.coe_toNNReal _ h]
  · simp

omit [IsProbabilityMeasure P] in
theorem lp_square (X : Lp ℝ 2 P) : ‖X‖ ^ 2 = ∫ ω, X ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [sq]

theorem realize_energy {E : Type*} [NormedAddCommGroup E]
    (R : ℕ → ℝ × ℝ → E → Prop) (B : ℕ → ℝ × ℝ → ℝ)
    (hr : ∀ n : ℕ, 0 < n → ∀ᵐ p ∂volume, ∃ X, R n p X ∧ ‖X‖ ^ 2 = B n p)
    (hl : Tendsto (fun n => ∫ p, B n p) atTop (𝓝 0)) :
    ∃ X : ℕ → ℝ × ℝ → E, (∀ n : ℕ, 0 < n → ∀ᵐ p ∂volume, R n p (X n p)) ∧
      Tendsto (fun n => ∫ p, ‖X n p‖ ^ 2) atTop (𝓝 0) := by
  classical
  let X (n : ℕ) (p : ℝ × ℝ) := if h : ∃ x, R n p x ∧ ‖x‖ ^ 2 = B n p then h.choose else 0
  have eq (n : ℕ) (hn : 0 < n) : ∀ᵐ p ∂volume, R n p (X n p) ∧ ‖X n p‖ ^ 2 = B n p := by
    filter_upwards [hr n hn] with p hp
    simp only [X, dite_eq_left hp]
    exact hp.choose_spec
  refine ⟨X, fun n hn => (eq n hn).mono fun _ h => h.1, hl.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact integral_congr_ae ((eq n hn).mono fun _ h => h.2.symm)

def delta (n : ℕ) (T : ℝ) (p q : ℝ × ℝ) := impulse n T q.1 q.2 p

theorem delta_measurable (n : ℕ) (T : ℝ) (p : ℝ × ℝ) : Measurable (delta n T p) :=
  impulse_joint n T measurable_fst measurable_snd measurable_const

theorem marked_convolution (D : Stable.MarkedPRM a P F) {T : ℝ} (hT : 0 < T)
    {f : Ω × Stable.Point → ℝ} (h : Stable.MarkedPredictable F f)
    (hi : MemLp f 2 (P.prod (Stable.intensity a))) :
    ∃ X : ℕ → ℝ × ℝ → Lp ℝ 2 P,
      (∀ n : ℕ, 0 < n → ∀ᵐ p ∂volume,
        ∃ hf, X n p = D.predictableIntegral (mark_pred (delta_measurable n T p) h) hf) ∧
      Tendsto (fun n => ∫ p, ‖X n p‖ ^ 2) atTop (𝓝 0) := by
  have hs : Measurable (fun z : Ω × Stable.Point => (z.2.1 : ℝ)) := by fun_prop
  have hy : Measurable (fun z : Ω × Stable.Point => z.2.2.1) := by fun_prop
  refine realize_energy (E := Lp ℝ 2 P)
    (fun n p X => ∃ hf, X = D.predictableIntegral (mark_pred (delta_measurable n T p) h) hf)
    (fun n p => ∫ z, noiseErr n T (fun z => (z.2.1 : ℝ)) (fun z => z.2.2.1) f p z ^ 2
      ∂P.prod (Stable.intensity a)) ?_ (noiseErr_limit hT hs hy h.measurable hi)
  intro n hn
  filter_upwards [noiseErr_sections hT hn hs hy h.measurable hi] with p hp
  have hk := mark_pred (delta_measurable n T p) h
  refine ⟨D.predictableIntegral hk hp, ⟨hp, rfl⟩, ?_⟩
  rw [lp_square]
  exact D.predictable_isometry hk hp

set_option maxHeartbeats 600000 in
theorem white_convolution (W : WhiteNoise P F) {T : ℝ} (hT : 0 < T)
    {f : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F f)
    (hi : MemLp (zeroExtendField f) 2 (volume.prod (P.prod volume))) :
    ∃ X : ℕ → ℝ × ℝ → Lp ℝ 2 P,
      (∀ n : ℕ, 0 < n → ∀ᵐ p ∂volume,
        ∃ hf, X n p = Real.sqrt 2 • predictableIntegral W
          (white_pred (delta_measurable n T p) h) hf) ∧
      Tendsto (fun n => ∫ p, ‖X n p‖ ^ 2) atTop (𝓝 0) := by
  have hs : Measurable (fun z : ℝ × Ω × ℝ => z.1) := measurable_fst
  have hy : Measurable (fun z : ℝ × Ω × ℝ => z.2.2) := measurable_snd.snd
  have hl := (noiseErr_limit hT hs hy h.measurable_zeroExtend hi).const_mul 2
  rw [mul_zero] at hl

  refine realize_energy (E := Lp ℝ 2 P)
    (fun n p X => ∃ hf, X = Real.sqrt 2 • predictableIntegral W
      (white_pred (delta_measurable n T p) h) hf)
    (fun n p => 2 * ∫ z, noiseErr n T Prod.fst (fun z => z.2.2) (zeroExtendField f) p z ^ 2
      ∂volume.prod (P.prod volume)) ?_ ?_
  case refine_2 => simpa only [integral_const_mul] using hl
  intro n hn
  filter_upwards [noiseErr_sections hT hn hs hy h.measurable_zeroExtend hi] with p hp
  have hk := white_pred (delta_measurable n T p) h
  have he : zeroExtendField (whiteWeight (delta n T p) f) =
      noiseErr n T Prod.fst (fun z => z.2.2) (zeroExtendField f) p :=
    funext (white_extend _ _)
  have hf : MemLp (zeroExtendField (whiteWeight (delta n T p) f)) 2
      (volume.prod (P.prod volume)) := by rw [he]; exact hp
  refine ⟨Real.sqrt 2 • predictableIntegral W hk hf, ⟨hf, rfl⟩, ?_⟩
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_predictableIntegral, lp_square]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz, he]

end Unified.Theory12
