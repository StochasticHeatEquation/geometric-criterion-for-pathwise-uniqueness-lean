import DF5Moment
import Unified.DotTakeover.WeightedComparison.DF5Weighted

/-! Critical-scale integration.  No independent defect-decay assumption:
    the adjacent-scale transport identity and the common unit-width bound
    yield the telescoping estimate on the expanded time interval. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}

variable {Φ : FiniteMeasure ℝ → ℝ} {E E' : ℕ → ℝ → ℝ → Ω → ℝ}

def Small (P : Measure Ω) (E : ℕ → ℝ → ℝ → Ω → ℝ) (ρ : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    (∀ᶠ n in atTop, IntegrableOn (spatialError P E n) (Icc a b)) ∧
    Tendsto (fun n => (∫ s in Icc a b, spatialError P E n s) / scale n^ρ)
      atTop (𝓝 0)

theorem change_version (e : errorInput P F X Y u v k E)
    (d : localInput P F Φ X Y k ρ (sectionError P F X Y u v k)) :
    localInput P F Φ X Y k ρ E := by
  intro ε he
  obtain ⟨K,b⟩ := d ε he
  refine ⟨K,fun n => ?_⟩
  filter_upwards [(e n).2,b n] with s es bs
  filter_upwards [es,bs] with x ex bx
  filter_upwards [ex,bx] with w ew bw
  rw [ew]
  exact bw

theorem integrated (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (mx : Marginal P F X k ρ Φ) (my : Marginal P F Y k ρ Φ)
    (ei : errorInput P F X Y u v k E)
    (loc : localInput P F Φ X Y k ρ E) : Small P E ρ := by
  intro a b ha ab
  obtain ⟨_,_,ix⟩ := narrow_cost px mx.cost a (b+2) ha (by linarith)
  obtain ⟨_,_,iy⟩ := narrow_cost py my.cost a (b+2) ha (by linarith)
  obtain ⟨U,hU,ux⟩ := mx.cost (a/2) (b+2) (by linarith) (by linarith)
  obtain ⟨V,hV,uy⟩ := my.cost (a/2) (b+2) (by linarith) (by linarith)
  obtain ⟨N,ib,pos,mono,id⟩ := areaSequence px py mf dom mx.restart my.restart ha ix iy
  let L := stepLoss P F Φ X Y k ρ
  let J (n : ℕ) (s : ℝ) := ∫ x, weight x * L n s x
  have it := lossTransportIntegrable (ρ := ρ) (L := J) ab ib id
  obtain ⟨M,hm,hp,tel⟩ := defectTransport (ρ := ρ) (D := J) ab.le ib pos mono id
  refine spatialToTime (D := L) (add_pos hU hV) hm hp tel ?_
  intro ε he
  obtain ⟨K,q⟩ := loc ε he
  refine ⟨K,?_⟩
  filter_upwards [it,scalesSmall (half_pos ha)] with n i hn
  obtain ⟨m₁,m₂⟩ := positiveMeasurable ei n
  have sub : Icc a b ⊆ Ioi (400*scale n) :=
    fun _ hs => show 400*scale n < _ by linarith [hs.1,scalePos n]
  refine ⟨i,m₁.aestronglyMeasurable,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset sub (q n)] with s hs h
  obtain ⟨j,r⟩ := lossLocalBound px py mf dom mx.restart my.restart ix iy ux uy hs hn he (E n s) h
  exact ⟨j,(m₂ s).aestronglyMeasurable,r⟩

/-- A fixed common version of E suffices.  The almost-every-time conclusion
    for G is upgraded to a single event for every time via denseAgreement,
    without imposing measurability of a coincidence set on the input paths. -/
theorem collapse (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (vx : variationInput P μ X) (vy : variationInput P μ Y)
    (rate : 1 ≤ k+ρ) (ei : errorInput P F X Y u v k E) (small : Small P E ρ) :
    ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
  let f := realPath X
  let g := realPath Y
  let G := meanGap P f g
  have loc : LocallyIntegrableOn G (Ioi 0) := gapLocally px py mx my
  have initial : Tendsto G (𝓝[>] 0) (𝓝 0) := initialByVariation vx.1 vy.1 vx.2 vy.2
  have pos (s) : 0 ≤ G s := integral_nonneg fun _ => gap_nonneg _ _
  have ht : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have cmp := weighted_sequence px py mx my ei
  have zero : ∀ᵐ s ∂volume.restrict (Ioi 0), G s = 0 := by
    refine positiveTimeCover fun a b a0 ab =>
      distributionZeroOn loc pos initial
        (criticalDistribution loc scalePos ht rate ?_) a0 ab
    intro a b ha hab
    rcases hab.eq_or_lt with rfl|lt
    · exact ⟨fun _ _ => 0,by simp,by simp⟩
    obtain ⟨i,sm⟩ := small a b ha lt
    refine ⟨spatialError P E,sm,?_⟩
    filter_upwards [i,scalesSmall ha] with n hi hn
    have sub : Icc a b ⊆ Ioi (400*scale n) :=
      fun _ hs => show 400*scale n < _ by linarith [hs.1,scalePos n]
    refine ⟨hi,?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (cmp n)] with s hs
    exact ⟨integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun _ => le_max_right _ _),hs⟩
  have eq : ∀ᵐ s ∂volume.restrict (Ioi 0), ∀ᵐ w ∂P, f w s = g w s := by
    filter_upwards [zero,ae_restrict_mem measurableSet_Ioi] with s hz hs
    have hi := (gapAtTime px py mx my hs).1
    have dz := (integral_eq_zero_iff_of_nonneg (fun _ => gap_nonneg _ _) hi).mp hz
    exact dz.mono fun _ h => gap_separates h
  have right := ((rightOfPath px).and (rightOfPath py)).mono
    (fun _ h t ht => And.intro (h.1 t ht) (h.2 t ht))
  filter_upwards [denseAgreement right eq] with w hw
  intro t
  simpa [f,g,realPath] using hw t t.2

theorem pair_one_width (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (vx : variationInput P μ X) (vy : variationInput P μ Y)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (sx : Marginal P F X k ρ Φ) (sy : Marginal P F Y k ρ Φ)
    (loc : localInput P F Φ X Y k ρ (sectionError P F X Y u v k))
    (rate : 1 ≤ k+ρ) : ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
  obtain ⟨E,ei⟩ := error_sequence px py k
  exact collapse px py mx my vx vy rate ei
    (integrated px py mf dom sx sy ei (change_version ei loc))

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.Small
#print axioms CriticalGeometry.DF5.Small
#check @CriticalGeometry.DF5.change_version
#print axioms CriticalGeometry.DF5.change_version
#check @CriticalGeometry.DF5.integrated
#print axioms CriticalGeometry.DF5.integrated
#check @CriticalGeometry.DF5.collapse
#print axioms CriticalGeometry.DF5.collapse
#check @CriticalGeometry.DF5.pair_one_width
#print axioms CriticalGeometry.DF5.pair_one_width
