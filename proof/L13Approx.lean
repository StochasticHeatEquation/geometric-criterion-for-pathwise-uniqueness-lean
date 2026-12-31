import L13Mesh

/- Exchange the quantifiers in the one-dimensional differentiation
   result using measurable convergence sets, without any uniform time
   regularity of the predictable multiplier. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology Unified.Conv
namespace OrderChain.Delayed
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open OrderChain.Discrete (Mesh)
open OrderChain.Innovations (Partition active index selected)
set_option maxHeartbeats 650000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {b : ScalarField Ω} {L T : ℝ}

def series (q : Mesh P) (n : ℕ) (p : ℝ × Ω × ℝ) : ℝ :=
  ∑ j ∈ Finset.range (q.N n),
    (Ioc (q.time n j) (q.time n (j+1))).indicator (fun _ => q.b p.2.1 n j p.2.2) p.1

lemma series_eq {q : Mesh P} (h : Partition q) (n : ℕ) (ω : Ω) (y : ℝ) {r : ℝ}
    (hr : r ∈ Ioc 0 q.horizon) :
    series q n (r,ω,y) = q.b ω n (index q n r) y := by
  have hu := selected h n hr
  rw [series,Finset.sum_eq_single (index q n r)]
  · exact indicator_of_mem hu.2 _
  · intro j hj hne
    exact indicator_of_notMem (show r ∉ Ioc (q.time n j) (q.time n (j+1)) from fun h' =>
      hne (Innovations.active_unique ⟨Finset.mem_range.mp hj,h'⟩ hu)) _
  exact fun hn => (hn (Finset.mem_range.mpr hu.1)).elim

lemma series_meas {q : Mesh P} (h : Propagation.Simple F q) (n : ℕ) : Measurable (series q n) := by
  unfold series
  apply Finset.measurable_fun_sum
  intro j hj
  have ha : Measurable (fun p : Ω × ℝ => q.b p.1 n j p.2) :=
    (h.joint n j (Finset.mem_range.mp hj)).mono (MeasurableSpace.prod_mono (F.le _) le_rfl) le_rfl
  have ht := (ha.comp (measurable_snd (α:=ℝ))).indicator
    (measurable_fst (measurableSet_Ioc (a:=q.time n j) (b:=q.time n (j+1))))
  exact ht

lemma near_node {q : Mesh P} (h : Partition q) (n : ℕ) {r : ℝ} (hr : r ∈ Ioc 0 q.horizon) :
    |q.time n (index q n r) - r| ≤ q.step n := by
  have hi := (selected h n hr).2
  have hs := q.grid.step n (index q n r)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hi.1.le.trans hi.2))] at hs
  rw [abs_of_neg (sub_neg.mpr hi.1)]
  linarith [hi.2]

variable (P : Measure Ω) (U : ℝ≥0) (hp : PredictableField F b) (hl : 0 ≤ L)
    (hb : ∀ s ω y, |b s ω y| ≤ L)

lemma sections (ω : Ω) (y : ℝ) :
    ∀ᵐ r ∂volume, r ∈ Ioc (0:ℝ) (U:ℝ) →
      Tendsto (fun n => series (mesh P U hp hl hb) n (r,ω,y))
        atTop (𝓝 (b r.toNNReal ω y)) := by
  filter_upwards [almost (scalar hp ω y) (fun r => hb r.toNNReal ω y)] with r hr ha
  let q := mesh P U hp hl hb
  have hq := partition P U hp hl hb
  have he := hr (fun n => q.time n (index q n r)) (width U) (small U) (pos U.coe_nonneg)
    (fun n => near_node hq n ha)
  apply he.congr'
  exact Eventually.of_forall fun n => (series_eq hq n ω y ha).symm

variable [IsProbabilityMeasure P]

theorem approximation : Innovations.Approximation (mesh P U hp hl hb) b := by
  let q := mesh P U hp hl hb
  refine ⟨coeff hp,hb,?_⟩
  let good := fun r (z : Ω × ℝ) =>
    Tendsto (fun n => series q n (r,z)) atTop (𝓝 (b r.toNNReal z.1 z.2))
  have ht : Tail.Pred F b := hp
  have hm : Measurable (fun p : ℝ × Ω × ℝ => b p.1.toNNReal p.2.1 p.2.2) :=
    ht.meas.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  have hA : MeasurableSet {p : ℝ × Ω × ℝ | good p.1 p.2} :=
    measurableSet_tendsto_fun (series_meas (simple P U hp hl hb)) hm
  have hB : MeasurableSet {p : ℝ × Ω × ℝ | p.1 ∈ Ioc (0:ℝ) (U:ℝ) → good p.1 p.2} := by
    simp only [imp_iff_not_or]
    exact (measurable_fst measurableSet_Ioc).compl.union hA
  have he : ∀ᵐ r ∂volume, ∀ᵐ z ∂P.prod (volume : Measure ℝ),
      r ∈ Ioc (0:ℝ) (U:ℝ) → good r z := by
    apply (Measure.ae_ae_comm (p:=fun r z => r ∈ Ioc (0:ℝ) (U:ℝ) → good r z) hB).mpr
    exact ae_of_all _ fun z => sections P U hp hl hb z.1 z.2
  filter_upwards [he] with r hr ha
  have h₁ := Measure.ae_ae_of_ae_prod hr
  filter_upwards [h₁] with ω hw
  filter_upwards [hw] with y hy
  exact (hy ha).congr' (Eventually.of_forall fun n => series_eq (partition P U hp hl hb) n ω y ha)

def scheme : Observations.Scheme P F U b where
  q _ := mesh P U hp hl hb
  horizon _ := Real.toNNReal_coe
  grid _ := partition P U hp hl hb
  step _ := simple P U hp hl hb
  approx _ := approximation P U hp hl hb

end OrderChain.Delayed
#check OrderChain.Delayed.approximation
#check OrderChain.Delayed.scheme
#print axioms OrderChain.Delayed.approximation
#print axioms OrderChain.Delayed.scheme
