import Unified.Theory11.Quiet
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {M : ℝ} {s t T u : ℝ≥0}
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X Y : Ω → Path D}
    {x y : Path D} {a b : Ω → State D} {τ r : Ω → ℝ≥0}
    {g f : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}


abbrev large (P : Model D) (M : ℝ) (i : ↥D) (q : Point) :=
  q.2.1 ∈ Ico (cell P i) (cell P i + P.l) ∧ M < q.2.2

def raiseAt (P : Model D) (M : ℝ) (p : Point) (v : State D) (i : ↥D) : ℝ :=
  v i + if large P M i p then p.2.2 * P.e i * P.b (v i) / P.l else 0

lemma raise_zero (P : Model D) (hM : 0 < M) (v : State D) : raiseAt P M 0 v = v := by
  funext i
  simp [raiseAt,large,hM.not_gt]

lemma raise_jump {p : Point} {i : ↥D} (hM : 0 < M) (hp : large P M i p) (v : State D) :
    raiseAt P M p v = jump P (actualMark i p (hM.trans hp.2)) v := by
  funext j
  have he : large P M j p ↔ j = i :=
    ⟨fun h => site_unique h.1 hp.1,fun h => h.symm ▸ hp⟩
  by_cases h : j = i
  · rw [raiseAt,ite_eq_left (he.mpr h),jump,ite_eq_left (show j = (actualMark i p (hM.trans hp.2)).site from h)]
    rfl
  · rw [raiseAt,ite_eq_right (mt he.mp h),jump,ite_eq_right (show j ≠ (actualMark i p (hM.trans hp.2)).site from h)]

lemma raise_mono (P : Model D) (hM : 0 < M) (p : Point) : Monotone (raiseAt P M p) := by
  intro v w hv i
  apply add_le_add (hv i)
  split
  · next h => exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (P.mono (hv i))
      (mul_nonneg (hM.trans h.2).le (e_nonneg P i))) P.hl.le
  · exact le_rfl

lemma raise_meas (P : Model D) (M : ℝ) {p : Ω → Point} (hp : Measurable p)
    (ha : Measurable a) : Measurable (fun ω => raiseAt P M (p ω) (a ω)) := by
  obtain ⟨K,hK⟩ := P.lip
  apply measurable_pi_iff.mpr
  intro i
  have hi := measurable_pi_iff.mp ha i
  have hm : MeasurableSet {ω | large P M i (p ω)} :=
    (hp.snd.fst measurableSet_Ico).inter (hp.snd.snd measurableSet_Ioi)
  exact hi.add (Measurable.ite hm
    (((hp.snd.snd.mul_const _).mul (hK.continuous.measurable.comp hi)).div_const _) measurable_const)

/-- Only a possible terminal atom can occur on (s,t]. Zero encodes the
empty slab, including a padded interval of length zero. -/
structure One (P : Model D) (M : ℝ) (ν : Measure Point) (s t : ℝ≥0) (p : Point) : Prop where
  unique : ∀ q : Point, ν {q} ≠ 0 → q.1 ∈ Ioc s t → ∀ i, large P M i q → q = p
  endpt : p = 0 ∨ (s < t ∧ p.1 = t ∧ ν {p} = 1 ∧ ∃ i, large P M i p)

structure Cut (P : Model D) (N : MarkedPRM α μ F) (M : ℝ) (τ r : Ω → ℝ≥0)
    (p : Ω → Point) : Prop where
  stop : IsStoppingTime F (fun ω => (r ω : WithTop ℝ≥0))
  le : ∀ ω, τ ω ≤ r ω
  seen : Measurable[stop.measurableSpace] p
  one : ∀ᵐ ω ∂μ, One P M (N.N ω) (τ ω) (r ω) (p ω)

variable {p : Ω → Point}

def nextStart (P : Model D) (M : ℝ) (r : Ω → ℝ≥0) (p : Ω → Point)
    (X : Ω → Path D) (ω : Ω) := raiseAt P M (p ω) (X ω (r ω))

theorem next_meas (c : Cut P N M τ r p) (h : After P N τ T M a X) :
    Measurable[c.stop.measurableSpace] (nextStart P M r p X) :=
  @raise_meas D Ω c.stop.measurableSpace _ P M _ c.seen (sample_vector c.stop h.adapted h.paths)

theorem next_left [F.IsComplete μ] (c : Cut P N M τ r p) (h : After P N τ T M a X)
    (hM : 0 < M) (ht : ∀ ω, r ω ≤ τ ω+T) :
    ∀ᵐ ω ∂μ, (p ω = 0 → nextStart P M r p X ω = X ω (r ω)) ∧
      (p ω ≠ 0 → nextStart P M r p X ω = raiseAt P M (p ω) (pre (X ω) (r ω))) := by
  filter_upwards [c.one,after_quiet h] with ω hw hq
  refine ⟨fun he => by rw [nextStart,he,raise_zero P hM],fun he => ?_⟩
  obtain ⟨hs,hr,hp,i,hi⟩ := hw.endpt.resolve_left he
  have hu := hq (p ω) (hp ▸ one_ne_zero) hi.2 (by rw [hr]; exact ⟨hs,ht ω⟩)
  rw [hr] at hu
  rw [hu]
  rfl

def spliceAt (r : Ω → ℝ≥0) (X Y : Ω → Path D) (ω : Ω) (v : ℝ≥0) :=
  if r ω ≤ v then Y ω v else X ω v

lemma spliceAt_adapted (hr : IsStoppingTime F (fun ω => (r ω : WithTop ℝ≥0)))
    (hx : Adapted F (fun t ω => X ω t)) (hy : Adapted F (fun t ω => Y ω t)) :
    Adapted F (fun t ω => spliceAt r X Y ω t) := by
  intro v
  have hm : MeasurableSet[F v] {ω | r ω ≤ v} := by
    convert hr v using 1
    ext ω
    simp only [mem_ofPred_eq,WithTop.coe_le_coe]
  let : MeasurableSpace Ω := F v
  exact Measurable.ite hm (hy v) (hx v)

omit m in
lemma spliceAt_cadlag {ω : Ω} (hx : IsCadlag (X ω)) (hy : IsCadlag (Y ω)) (r : Ω → ℝ≥0) :
    IsCadlag (spliceAt r X Y ω) := by
  constructor
  · intro v
    change Tendsto _ _ (𝓝 (spliceAt r X Y ω v))
    by_cases h : r ω ≤ v
    · rw [spliceAt,ite_eq_left h]
      apply (hy.isRightContinuous v).tendsto.congr'
      filter_upwards [self_mem_nhdsWithin] with w hw using
        (ite_eq_left (h.trans (show v < w from hw).le)).symm
    rw [spliceAt,ite_eq_right h]
    apply (hx.isRightContinuous v).tendsto.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))] with w hw using
      (ite_eq_right (not_le.mpr (show w < r ω from hw))).symm
  · intro v
    by_cases h : r ω < v
    · refine ⟨_,(hy.tendsto_nhdsLT_leftLim v).congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with w hw using
        (ite_eq_left (show r ω < w from hw).le).symm
    refine ⟨_,(hx.tendsto_nhdsLT_leftLim v).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw using
      (ite_eq_right (not_le.mpr ((show w < v from hw).trans_le (le_of_not_gt h)))).symm


theorem after_exists [F.IsComplete μ] [F.IsRightContinuous]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (N : MarkedPRM α μ F) (P : Model D) (T : ℝ≥0) (hM : 0 < M)
    (ha : Measurable[hτ.measurableSpace] a) : ∃ X, After P N τ T M a X := by
  obtain ⟨L⟩ := scheme_exists P α hM T
  obtain ⟨_,h⟩ := restart_family hτ L N
  obtain ⟨X,_,_,hx,_⟩ := h a ha
  exact ⟨_,hx⟩

theorem cut_next [F.IsComplete μ] [F.IsRightContinuous]
    (c : Cut P N M τ r p) (h : After P N τ T M a X) (hM : 0 < M) :
    ∃ Y, After P N r T M (nextStart P M r p X) Y ∧
      Adapted F (fun t ω => spliceAt r X Y ω t) ∧ (∀ ω, IsCadlag (spliceAt r X Y ω)) ∧
      (∀ ω, spliceAt r X Y ω (r ω) = nextStart P M r p X ω) := by
  obtain ⟨Y,hy⟩ := after_exists c.stop N P T hM (next_meas c h)
  exact ⟨Y,hy,spliceAt_adapted c.stop h.adapted hy.adapted,
    fun ω => spliceAt_cadlag (h.paths ω) (hy.paths ω) r,fun ω => by simp [spliceAt,hy.start]⟩


end Unified.Theory11
