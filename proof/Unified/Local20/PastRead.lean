import Unified.Local20.PastBall
import Unified.Local20.Carrier

/-! Reconstruct a predictable representative from past ball observations. -/
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local20.Past
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}

private theorem gate {s : ℝ≥0} {g : Ω → ℝ} (h : Measurable[F s] g) :
    Measurable[F.predictable] (fun z : ℝ≥0 × Ω => if s < z.1 then g z.2 else 0) := by
  intro A hA
  have hs := measurableSet_predictable_Ioi_prod (h hA)
  have ht := measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ
  by_cases hz : 0 ∈ A
  · convert hs.union ht.compl using 1
    ext z
    by_cases he : s < z.1 <;> simp [he,hz]
  · convert hs using 1
    ext z
    by_cases he : s < z.1 <;> simp [he,hz]

def sample (Y : Ω → Hilbert) (n : ℕ) (t : ℝ≥0) (ω : Ω) (x : ℝ) :=
  let q := center n (t,x)
  if cutoff n q < t then obs n q (Y ω) else 0

theorem sample_pred {Y : Ω → Hilbert} (n : ℕ)
    (h : ∀ q, Measurable[F (cutoff n q)] (fun ω => obs n q (Y ω))) :
    Tail.Pred F (sample Y n) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let point := fun z : (ℝ≥0 × Ω) × ℝ => ((z.1.1:ℝ),z.2)
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => (z.1.1:ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      ((SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst)
  let G := fun i (z : (ℝ≥0 × Ω) × ℝ) =>
    if cutoff n (denseSeq Plane i) < z.1.1 then obs n (denseSeq Plane i) (Y z.1.2) else 0
  have hg (i) : Measurable (G i) := (gate (h (denseSeq Plane i))).comp measurable_fst
  apply Measurable.find (p := fun i z => denseSeq Plane i ∈ window n (point z))
    hg _ (fun z => found n (point z))
  intro i
  exact ((measurableSet_lt (ht.sub measurable_const) measurable_const).inter
    (measurableSet_lt measurable_const (ht.sub measurable_const))).inter
      ((measurableSet_lt (measurable_snd.sub measurable_const) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_snd.add measurable_const)))

def read (Y : Ω → Hilbert) (ω : Ω) (p : Plane) :=
  limUnder atTop (fun n => sample Y n p.1.toNNReal ω p.2) / weight p

theorem read_pred {Y : Ω → Hilbert}
    (h : ∀ n q, Measurable[F (cutoff n q)] (fun ω => obs n q (Y ω))) :
    Tail.Pred F (readField (read Y)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm (n) : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => sample Y n z.1.1 z.1.2 z.2) :=
    sample_pred n (h n)
  have hl := (StronglyMeasurable.limUnder (l := atTop) (fun n => (hm n).stronglyMeasurable)).measurable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => (z.1.1:ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      ((SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst)
  unfold Tail.Pred readField read
  simp only [Real.toNNReal_coe]
  exact hl.div (measurable_weight.comp (ht.prodMk measurable_snd))

theorem read_meas {Y : Ω → Hilbert}
    (h : ∀ n q, Measurable[F (cutoff n q)] (fun ω => obs n q (Y ω))) (ω : Ω) :
    Measurable (read Y ω) := by
  have hm (n) : Measurable (fun p : Plane => sample Y n p.1.toNNReal ω p.2) :=
    (sample_pred n (h n)).meas.comp (f := fun p : Plane => (ω,p)) measurable_prodMk_left
  exact (StronglyMeasurable.limUnder (l := atTop)
    (fun n => (hm n).stronglyMeasurable)).measurable.div measurable_weight

omit m in
theorem read_rep (Y : Ω → Hilbert) (ω : Ω) :
    Y ω =ᵐ[slab] weight • read Y ω := by
  filter_upwards [obs_limit (Y ω),slab_interior] with p hp ht
  have hl : Tendsto (fun n => sample Y n p.1.toNNReal ω p.2) atTop (𝓝 (Y ω p)) := by
    refine hp.congr' (Eventually.of_forall fun n => ?_)
    have hc : cutoff n (center n p) < p.1.toNNReal :=
      (NNReal.coe_lt_coe).mp (by rw [Real.coe_toNNReal _ ht.1.le]; exact strictly_past n p ht.1)
    simp only [sample,Real.coe_toNNReal _ ht.1.le, Prod.mk.eta, ite_eq_left hc]
  change Y ω p = weight p * read Y ω p
  rw [read,hl.limUnder_eq,mul_div_cancel₀ _ (weight_pos ht.2.le p.2).ne']

end Unified.Local20.Past

#check Unified.Local20.Past.read_pred
#print axioms Unified.Local20.Past.sample_pred
#print axioms Unified.Local20.Past.read_pred
#print axioms Unified.Local20.Past.read_meas
#print axioms Unified.Local20.Past.read_rep
