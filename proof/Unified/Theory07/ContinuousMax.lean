import Unified.Theory07.FirstCross
import Mathlib.MeasureTheory.Measure.Continuity

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}


def over (V : ℝ≥0 → Ω → ℝ) (s : Set ℝ≥0) (a : ℝ) := {ω | ∃ t ∈ s, a < V t ω}
def hits (V : ℝ≥0 → Ω → ℝ) (s : Set ℝ≥0) (a : ℝ) := {ω | ∃ t ∈ s, a ≤ V t ω}

omit [IsProbabilityMeasure P] in
theorem dense_over {s : Set ℝ≥0} {f : ℕ → s} (hf : DenseRange f)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => W t ω) (a : ℝ) :
    over W s a =ᵐ[P] ⋃ n, crossing W a (f n) := by
  filter_upwards [hc] with ω hw
  change (∃ t ∈ s, a < W t ω) ↔ ω ∈ ⋃ n, crossing W a (f n)
  rw [mem_iUnion]
  constructor
  · rintro ⟨t,ht,he⟩
    exact hf.exists_mem_open (s := {v : s | a < W v ω})
      (isOpen_lt continuous_const (hw.comp continuous_subtypeVal)) ⟨⟨t,ht⟩,he⟩
  · rintro ⟨n,hn⟩
    exact ⟨_,(f n).property,hn⟩

omit [IsProbabilityMeasure P] in
theorem over_nullMeas (hm : ∀ t, AEMeasurable (W t) P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => W t ω) (s : Set ℝ≥0) (a : ℝ) :
    NullMeasurableSet (over W s a) P := by
  rcases s.eq_empty_or_nonempty with he|hs
  · simp [he,over]
  let := hs.to_subtype
  obtain ⟨f,hf⟩ := TopologicalSpace.exists_dense_seq s
  apply NullMeasurableSet.congr _ (dense_over hf hc a).symm
  exact .iUnion fun n => nullMeasurableSet_lt aemeasurable_const (hm (f n))

def below (a : ℝ) (n : ℕ) := a - 1 / (n + 1 : ℝ)

theorem below_lt (a : ℝ) (n : ℕ) : below a n < a := sub_lt_self _ (by positivity)

theorem below_limit (a : ℝ) : Tendsto (below a) atTop (𝓝 a) := by
  unfold below
  simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

omit [IsProbabilityMeasure P] in
theorem hits_nullMeas (hm : ∀ t, AEMeasurable (W t) P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => W t ω) {s : Set ℝ≥0} (hs : IsCompact s) (a : ℝ) :
    NullMeasurableSet (hits W s a) P := by
  refine (NullMeasurableSet.iInter fun n => over_nullMeas hm hc s (below a n)).congr ?_
  filter_upwards [hc] with ω hw
  change (ω ∈ ⋂ n, over W s (below a n)) ↔ ∃ t ∈ s, a ≤ W t ω
  rw [mem_iInter]
  constructor
  · intro hu
    obtain ⟨v,hv,_⟩ := hu 0
    obtain ⟨t,ht,hmt⟩ := hs.exists_isMaxOn ⟨v,hv⟩ hw.continuousOn
    refine ⟨t,ht,le_of_tendsto' (below_limit a) ?_⟩
    intro n
    obtain ⟨w,hw',hw''⟩ := hu n
    exact hw''.le.trans (hmt hw')
  · rintro ⟨t,ht,he⟩ n
    exact ⟨t,ht,(below_lt a n).trans_le he⟩

theorem strict_max (h : IsBrownianReal W P) (hT : 0 < T) (ha : 0 ≤ a) :
    P.real (over W (Iic T) a) ≤ 2*exp (-(a^2)/(2*T)) := by
  classical
  let : Nonempty (Iic T) := ⟨⟨T,mem_Iic.mpr le_rfl⟩⟩
  obtain ⟨f,hf⟩ := TopologicalSpace.exists_dense_seq (Iic T)
  let g (n : ℕ) := (Finset.range n).image (fun i => (f i).val)
  let A (n : ℕ) := ⋃ t ∈ g n, crossing W a t
  have hm : Monotone A := by
    intro n m hnm ω hw
    obtain ⟨t,ht,ht'⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨t,Finset.image_mono (fun i => (f i).val) (Finset.range_mono hnm) ht,ht'⟩
  have he : (⋃ n, crossing W a (f n)) = ⋃ n, A n := by
    ext ω
    simp only [mem_iUnion,A,g,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨n+1,_,⟨n,by omega,rfl⟩,hn⟩
    · rintro ⟨_,_,⟨n,_,rfl⟩,hn⟩
      exact ⟨n,hn⟩
  rw [measureReal_def,measure_congr (dense_over hf h.cont a),he]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iUnion_atTop hm)) ?_
  intro n
  apply finite_max h.toIsPreBrownianReal hT ha (g n)
  intro t ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  exact (f i).property

def absW (W : ℝ≥0 → Ω → ℝ) := fun t ω => |W t ω|

theorem abs_max (h : IsBrownianReal W P) (hT : 0 < T) (ha : 0 < a) :
    P.real (hits (absW W) (Iic T) a) ≤ 4*exp (-(a^2)/(2*T)) := by
  have hc : Continuous (fun b : ℝ => 4*exp (-(b^2)/(2*T))) := by fun_prop
  refine ge_of_tendsto (hc.continuousAt.tendsto.comp (below_limit a)) ?_
  filter_upwards [(below_limit a).eventually (lt_mem_nhds ha)] with n hn
  have hsub : hits (absW W) (Iic T) a ⊆ over W (Iic T) (below a n) ∪
      over (-W) (Iic T) (below a n) := by
    rintro ω ⟨t,ht,he⟩
    rcases lt_abs.mp ((below_lt a n).trans_le he) with hu|hu
    · exact Or.inl ⟨t,ht,hu⟩
    · exact Or.inr ⟨t,ht,by simpa using hu⟩
  refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans ?_
  have hn' : 0 ≤ below a n := le_of_lt hn
  refine (add_le_add (strict_max h hT hn') (strict_max h.neg hT hn')).trans_eq ?_
  dsimp
  ring

theorem compact_times (T : ℝ≥0) : IsCompact (Iic T) := by
  rw [← Icc_bot]
  exact isCompact_Icc

def supEvent (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (a : ℝ) :=
  {ω | a ≤ sSup ((fun t => |W t ω|) '' Iic T)}

omit [IsProbabilityMeasure P] in
theorem supEvent_ae (h : IsBrownianReal W P) (T : ℝ≥0) (a : ℝ) :
    supEvent W T a =ᵐ[P] hits (absW W) (Iic T) a := by
  filter_upwards [h.cont] with ω hw
  obtain ⟨t,ht,hmt⟩ := (compact_times T).exists_isMaxOn ⟨T,mem_Iic.mpr le_rfl⟩ hw.abs.continuousOn
  have hg : IsGreatest ((fun v => |W v ω|) '' Iic T) |W t ω| := by
    refine ⟨⟨t,ht,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hmt hv
  change a ≤ sSup ((fun t => |W t ω|) '' Iic T) ↔ ∃ t ∈ Iic T, a ≤ |W t ω|
  rw [hg.csSup_eq]
  exact ⟨fun ha => ⟨t,ht,ha⟩,fun ⟨v,hv,he⟩ => he.trans (hmt hv)⟩

omit [IsProbabilityMeasure P] in
theorem supEvent_nullMeas (h : IsBrownianReal W P) (T : ℝ≥0) (a : ℝ) :
    NullMeasurableSet (supEvent W T a) P := by
  refine NullMeasurableSet.congr ?_ (supEvent_ae h T a).symm
  exact hits_nullMeas (fun t => continuous_abs.measurable.comp_aemeasurable (h.aemeasurable t))
    (h.cont.mono fun _ hc => hc.abs) (compact_times T) a

theorem supEvent_bound (h : IsBrownianReal W P) (hT : 0 < T) (ha : 0 < a) :
    P.real (supEvent W T a) ≤ 4*exp (-(a^2)/(2*T)) := by
  rw [measureReal_def,measure_congr (supEvent_ae h T a)]
  exact abs_max h hT ha

#print axioms dense_over
#print axioms over_nullMeas
#print axioms below_lt
#print axioms below_limit
#print axioms hits_nullMeas
#print axioms strict_max
#print axioms abs_max
#print axioms compact_times
#print axioms supEvent_ae
#print axioms supEvent_nullMeas
#print axioms supEvent_bound
end Unified.Theory07.Killing
