import G19MarkIntensity
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {r s : Scalar Ω} {P : Measure Ω} [IsProbabilityMeasure P]

def shrinkMark (r : Scalar Ω) (g : Ω × Point → ℝ) (z : Ω × Point) :=
  g (z.1,scaleMark r z.1 z.2)

def floorMark (n : ℕ) : ℝ := 1 / (n+1:ℝ)
theorem floorMark_pos (n : ℕ) : 0 < floorMark n := by unfold floorMark; positivity

theorem cut_finite (a : Stable.Index) (n : ℕ) :
    marks a (Iic 0 ∪ Ioi (floorMark n)) < ∞ := by
  refine (measure_union_le _ _).trans_lt ?_
  rw [marks_nonpositive,zero_add]
  have h : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioi (floorMark n)) (marks a) := by
    simpa using (large_moment_iff a 0 (floorMark_pos n)).mpr (zero_lt_one.trans a.property.1)
  simpa using (integrableOn_const_iff (C:=(1:ℝ))).mp h

abbrev posTime := (volume : Measure ℝ).comap NNReal.toReal

local instance posTimeSigma : SigmaFinite posTime :=
  SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable

def grow (a : Stable.Index) (n : ℕ) : Window a where
  carrier := spanningSets posTime n ×ˢ spanningSets (volume : Measure ℝ) n ×ˢ
    (Iic 0 ∪ Ioi (floorMark n))
  measurable := (measurableSet_spanningSets _ _).prod ((measurableSet_spanningSets _ _).prod
    (measurableSet_Iic.union measurableSet_Ioi))
  finite := by
    rw [intensity_rectangle]
    exact ENNReal.mul_ne_top (measure_spanningSets_lt_top posTime n).ne
      (ENNReal.mul_ne_top (measure_spanningSets_lt_top _ _).ne (cut_finite a n).ne)

theorem grow_cover (a : Stable.Index) (q : Point) :
    ∀ᶠ n in atTop, q ∈ (grow a n).carrier := by
  have ex {E : Type} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] (x : E) :
      ∀ᶠ n in atTop, x ∈ spanningSets μ n := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, spanningSets μ n by simp)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact monotone_spanningSets _ hm hn
  have mark : ∀ᶠ n in atTop, q.2.2 ∈ Iic 0 ∪ Ioi (floorMark n) := by
    rcases le_or_gt q.2.2 0 with hn|hp
    · exact Eventually.of_forall fun _ => Or.inl hn
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hp)).mono fun _ h => Or.inr h
  filter_upwards [ex posTime q.1,ex (volume : Measure ℝ) q.2.1,mark] with n hn hm h
  exact ⟨hn,hm,h⟩

def growClip (a : Stable.Index) (g : Ω × Point → ℝ) :=
  trunc (grow a) Nat.cast g

theorem approx_grow {g : Ω × Point → ℝ} (pg : MarkedPredictable F g) (a : Stable.Index) :
    Approx a F g (growClip a g) :=
  trunc_approx pg _ (grow_cover a) _ (fun _ => Nat.cast_nonneg _) tendsto_natCast_atTop_atTop

theorem grow_zero {g : Ω × Point → ℝ} (gz : ∀ w t x, g (w,t,x,0) = 0)
    (a : Stable.Index) (n : ℕ) (w : Ω) (t : ℝ≥0) (x : ℝ) :
    growClip a g n (w,t,x,0) = 0 := by
  by_cases h : (t,x,(0:ℝ)) ∈ (grow a n).carrier
  · simp [growClip,trunc,h,gz]
  simp [growClip,trunc,h]

theorem shrink_approx {g : Ω × Point → ℝ} (pg : MarkedPredictable F g)
    (gz : ∀ w t x, g (w,t,x,0) = 0) (a : Stable.Index)
    (pr : PredictableField F r) (hr : ∀ t w x, r t w x ∈ Icc 0 1) :
    Approx a F (shrinkMark r g) (fun n => shrinkMark r (growClip a g n)) := by
  have ag := approx_grow pg a
  refine ⟨?_,fun n z => ag.dom n (z.1,scaleMark r z.1 z.2),
    fun z => ag.lim (z.1,scaleMark r z.1 z.2)⟩
  intro n
  obtain ⟨B,hB⟩ := (ag.finite n).bounded
  refine ⟨scale_predictable pr (ag.finite n).pred,
    ⟨B,fun z => hB (z.1,scaleMark r z.1 z.2)⟩,grow a n,?_⟩
  rintro ⟨w,t,x,z⟩ h
  change growClip a g n (w,t,x,r t w x * z) = 0
  by_cases hy : r t w x * z = 0
  · rw [hy,grow_zero gz]
  by_cases hp : 0 ≤ r t w x
  · unfold growClip trunc
    refine indicator_of_notMem ?_ _
    rintro ⟨ht,hx,hm⟩
    apply h
    refine ⟨ht,hx,?_⟩
    rcases le_or_gt z 0 with hz|hz
    · exact Or.inl hz
    rcases hm with hm|hm
    · exact False.elim (hy (le_antisymm hm (mul_nonneg hp hz.le)))
    exact Or.inr (lt_of_lt_of_le (show floorMark n < r t w x * z from hm) (mul_le_of_le_one_left hz.le (hr t w x).2))
  exact False.elim (hp (hr t w x).1)

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.shrinkMark
#print axioms SHEUnified.Group19.Triangle.shrinkMark
#check @SHEUnified.Group19.Triangle.floorMark
#print axioms SHEUnified.Group19.Triangle.floorMark
#check @SHEUnified.Group19.Triangle.floorMark_pos
#print axioms SHEUnified.Group19.Triangle.floorMark_pos
#check @SHEUnified.Group19.Triangle.cut_finite
#print axioms SHEUnified.Group19.Triangle.cut_finite
#check @SHEUnified.Group19.Triangle.posTime
#print axioms SHEUnified.Group19.Triangle.posTime
#check @SHEUnified.Group19.Triangle.grow
#print axioms SHEUnified.Group19.Triangle.grow
#check @SHEUnified.Group19.Triangle.grow_cover
#print axioms SHEUnified.Group19.Triangle.grow_cover
#check @SHEUnified.Group19.Triangle.growClip
#print axioms SHEUnified.Group19.Triangle.growClip
#check @SHEUnified.Group19.Triangle.approx_grow
#print axioms SHEUnified.Group19.Triangle.approx_grow
#check @SHEUnified.Group19.Triangle.grow_zero
#print axioms SHEUnified.Group19.Triangle.grow_zero
#check @SHEUnified.Group19.Triangle.shrink_approx
#print axioms SHEUnified.Group19.Triangle.shrink_approx

