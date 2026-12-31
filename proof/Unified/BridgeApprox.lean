import Unified.BridgeBudget
import Unified.PoissonJump
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

structure SimpleWindow (a : Index) (F : Filtration ℝ≥0 m) (g : Ω × Point → ℝ) : Prop where
  pred : MarkedPredictable F g
  bounded : ∃ B : ℝ, ∀ z, ‖g z‖ ≤ B
  support : ∃ A : Window a, ∀ z, z.2 ∉ A.carrier → g z = 0

theorem SimpleWindow.sub {f : Ω × Point → ℝ} (h : SimpleWindow a F f)
    (k : SimpleWindow a F g) : SimpleWindow a F (f - g) := by
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨C,hC⟩ := k.bounded
  obtain ⟨A,hA⟩ := h.support
  obtain ⟨S,hS⟩ := k.support
  refine ⟨Measurable.sub h.pred k.pred,⟨B+C,fun z =>
    (norm_sub_le _ _).trans (add_le_add (hB z) (hC z))⟩,
    ⟨⟨A.carrier ∪ S.carrier,A.measurable.union S.measurable,
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨A.finite,S.finite⟩) (measure_union_le ..)⟩,?_⟩⟩
  intro z hz
  simp [hA z (fun h => hz (.inl h)),hS z (fun h => hz (.inr h))]

theorem SimpleWindow.finite (h : SimpleWindow a F g) (ω : Ω) : IsFiniteMeasure (budget a g ω) := by
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨A,hA⟩ := h.support
  constructor
  rw [budget,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono (g := A.carrier.indicator (fun _ => ENNReal.ofReal B)) ?_) ?_
  · intro p
    by_cases hp : p ∈ A.carrier
    · rw [indicator_of_mem hp]
      exact (min_le_right ..).trans (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB _))
    · simp only [hA (ω,p) hp,cost_zero]; exact bot_le
  · rw [lintegral_indicator A.measurable,setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr A.finite)

structure Approx (a : Index) (F : Filtration ℝ≥0 m) (g : Ω × Point → ℝ)
    (u : ℕ → Ω × Point → ℝ) : Prop where
  finite : ∀ n, SimpleWindow a F (u n)
  dom : ∀ n z, |u n z| ≤ |g z|
  lim : ∀ z, Tendsto (fun n => u n z) atTop (𝓝 (g z))

def trunc (W : ℕ → Window a) (b : ℕ → ℝ) (g : Ω × Point → ℝ) (n : ℕ) (z : Ω × Point) :=
  (W n).carrier.indicator (fun p => max (-b n) (min (b n) (g (z.1,p)))) z.2

theorem trunc_approx (h : MarkedPredictable F g) (W : ℕ → Window a)
    (hw : ∀ p, ∀ᶠ n in atTop, p ∈ (W n).carrier)
    (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (hl : Tendsto b atTop atTop) :
    Approx a F g (trunc W b g) := by
  constructor
  · intro n
    refine ⟨?_,⟨b n,?_⟩,⟨W n,fun z hz => indicator_of_notMem hz _⟩⟩
    · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := by
        apply measurable_of_Ioi
        intro s
        convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ using 1
        ext p
        simp
      have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => (p.1.1,p.2)) :=
        (ht.comp measurable_fst).prodMk measurable_snd
      have hf := Measurable.max (measurable_const (a := -b n))
        (Measurable.min (measurable_const (a := b n)) h)
      unfold MarkedPredictable
      convert hf.indicator (hm (W n).measurable) using 1
      ext p
      by_cases hp : (p.1.1,p.2) ∈ (W n).carrier <;> simp [trunc,indicator,hp]
    · intro z
      unfold trunc
      by_cases hz : z.2 ∈ (W n).carrier
      · rw [indicator_of_mem hz,Real.norm_eq_abs,abs_le]
        exact ⟨le_max_left .., max_le (neg_le_self (hb n)) (min_le_left ..)⟩
      · rw [indicator_of_notMem hz,norm_zero]; exact hb n
  · intro n z
    unfold trunc
    by_cases hz : z.2 ∈ (W n).carrier
    · rw [indicator_of_mem hz,abs_le]
      exact ⟨le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans (hb n))
        (neg_abs_le _)),max_le ((neg_nonpos.mpr (hb n)).trans (abs_nonneg _))
        (min_le_of_right_le (le_abs_self _))⟩
    · rw [indicator_of_notMem hz,abs_zero]; exact abs_nonneg _
  · intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [hw z.2,hl.eventually (eventually_ge_atTop |g z|)] with n hn hk
    have hx := abs_le.mp hk
    rw [trunc,indicator_of_mem hn,min_eq_right hx.2,max_eq_right hx.1]

theorem canonical (h : MarkedPredictable F g) (a : Index) :
    Approx a F g (trunc (exhaustion a) Nat.cast g) := by
  apply trunc_approx h _ _ _ (fun n => Nat.cast_nonneg n) tendsto_natCast_atTop_atTop
  intro p
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets (intensity a) n by simp)
  filter_upwards [eventually_ge_atTop n] with k hk
  exact monotone_spanningSets _ hk hn

end Unified.Stable
