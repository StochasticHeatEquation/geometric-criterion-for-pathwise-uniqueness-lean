import Unified.BridgeCauchy

/-! Additivity of the compensated stable integral by simultaneous truncation.
A common support ensures domination even where the summands cancel. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Stable

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {g f : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

theorem cost_add (x y : ℝ) : cost (x+y) ≤ 4 * (cost x + cost y) := by
  rw [← sub_neg_eq_add]
  rcases le_total |x| |y| with h|h
  · exact (cost_diff h (abs_neg y).le).trans (mul_le_mul_right le_add_self _)
  · exact (cost_diff le_rfl ((abs_neg y).le.trans h)).trans (mul_le_mul_right le_self_add _)

omit [IsProbabilityMeasure P] in
theorem LocalCost.add (hg : LocalCost a P g) (hf : LocalCost a P f)
    (h : MarkedPredictable F g) (k : MarkedPredictable F f) : LocalCost a P (g+f) := by
  intro T
  filter_upwards [hg T,hf T] with ω hw hw'
  unfold spent at *
  refine lt_of_le_of_lt (lintegral_mono fun p => cost_add (g (ω,p)) (f (ω,p))) ?_
  have hm : Measurable (fun p => cost (g (ω,p))) :=
    cost_cont.measurable.comp (h.measurable.comp (measurable_const.prodMk measurable_id))
  have hm' : Measurable (fun p => cost (f (ω,p))) :=
    cost_cont.measurable.comp (k.measurable.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left hm]
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hw,hw'⟩)

def commonSet (a : Index) (g f : Ω × Point → ℝ) (n : ℕ) : Set (Ω × Point) :=
  {z | z.2 ∈ (exhaustion a n).carrier ∧ |g z| ≤ (n:ℝ) ∧ |f z| ≤ (n:ℝ)}

theorem common_approx (a : Index) (h : MarkedPredictable F g) (k : MarkedPredictable F f)
    {w : Ω × Point → ℝ} (hw : MarkedPredictable F w)
    (hb : ∀ z, |w z| ≤ |g z| + |f z|) :
    Approx a F w (fun n => (commonSet a g f n).indicator w) := by
  constructor
  · intro n
    refine ⟨?_,⟨(n:ℝ)+n,?_⟩,⟨exhaustion a n,?_⟩⟩
    · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := by
        apply measurable_of_Ioi
        intro s
        convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ using 1
        ext p
        simp
      have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => (p.1.1,p.2)) :=
        (ht.comp measurable_fst).prodMk measurable_snd
      have hs := (hm (exhaustion a n).measurable).inter
        ((measurableSet_le (continuous_abs.measurable.comp h) (measurable_const (a := (n:ℝ)))).inter
          (measurableSet_le (continuous_abs.measurable.comp k) (measurable_const (a := (n:ℝ)))))
      exact Measurable.indicator hw hs
    · intro z
      by_cases hz : z ∈ commonSet a g f n
      · rw [indicator_of_mem hz,Real.norm_eq_abs]
        exact (hb z).trans (add_le_add hz.2.1 hz.2.2)
      rw [indicator_of_notMem hz,norm_zero]
      positivity
    · intro z hz
      exact indicator_of_notMem (fun (he : z ∈ commonSet a g f n) => hz he.1) _
  · intro n z
    by_cases hz : z ∈ commonSet a g f n
    · rw [indicator_of_mem hz]
    rw [indicator_of_notMem hz,abs_zero]
    exact abs_nonneg _
  · intro z
    apply tendsto_const_nhds.congr'
    obtain ⟨j,hj⟩ := mem_iUnion.mp (show z.2 ∈ ⋃ n, spanningSets (intensity a) n by simp)
    filter_upwards [eventually_ge_atTop j,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |g z|),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f z|)] with n hn hg hf
    exact (indicator_of_mem (show z ∈ commonSet a g f n from
      ⟨monotone_spanningSets _ hn hj,hg,hf⟩) _).symm

theorem MarkedPRM.value_add (D : MarkedPRM a P F)
    (hs : SimpleWindow a F (g+f)) (hf : SimpleWindow a F f) :
    ∀ᵐ ω ∂P, ∀ t, D.value (g+f) t ω = D.value g t ω + D.value f t ω := by
  have he := D.value_sub hs hf
  rw [add_sub_cancel_right] at he
  filter_upwards [he] with ω hw t
  exact (eq_sub_iff_add_eq.mp (hw t)).symm

theorem MarkedPRM.Converges.add {D : MarkedPRM a P F}
    {u v : ℕ → Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    (hi : D.Converges u I) (hj : D.Converges v J)
    (hadd : ∀ n, SimpleWindow a F (u n + v n)) (hf : ∀ n, SimpleWindow a F (v n)) :
    D.Converges (fun n => u n + v n) (I+J) := by
  intro T ε he
  have ht := (hi T _ (half_pos he)).add (hj T _ (half_pos he))
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro n
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [D.value_add (hadd n) (hf n)] with ω hw
  rintro ⟨t,ht',h⟩
  simp only [hw, Pi.add_apply, add_sub_add_comm] at h
  by_cases hu : ε/2 < |D.value (u n) t ω - I t ω|
  · exact Or.inl ⟨t,ht',hu⟩
  · refine Or.inr ⟨t,ht',?_⟩
    have hb := h.trans_le (abs_add_le _ _)
    linarith

theorem IsIntegral.add {D : MarkedPRM a P F} {I J : ℝ≥0 → Ω → ℝ}
    (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (hj : IsIntegral D (fun ω p => f (ω,p)) J)
    (hg : LocalCost a P g) (hf : LocalCost a P f)
    (h : MarkedPredictable F g) (k : MarkedPredictable F f) :
    IsIntegral D (fun ω p => g (ω,p) + f (ω,p)) (I+J) := by
  have hu := common_approx a h k h (fun z => le_add_of_nonneg_right (abs_nonneg _))
  have hv := common_approx a h k k (fun z => le_add_of_nonneg_left (abs_nonneg _))
  have hk : MarkedPredictable F (g+f) := Measurable.add h k
  have hs := common_approx a h k hk (fun z => abs_add_le (g z) (f z))
  have hu' := (D.approx_iff hg h hu I).mpr hi
  have hv' := (D.approx_iff hf k hv J).mpr hj
  apply (D.approx_iff (hg.add hf h k) hk hs (I+J)).mp
  have he (n : ℕ) : (commonSet a g f n).indicator (g+f) =
      (commonSet a g f n).indicator g + (commonSet a g f n).indicator f := by
    funext z
    by_cases hz : z ∈ commonSet a g f n <;> simp [hz]
  simp_rw [he]
  apply hu'.add hv' _ hv.finite
  intro n
  rw [← he]
  exact hs.finite n

end Unified.Stable
