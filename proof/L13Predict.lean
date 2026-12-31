import L13Average

/- The averaging window lies entirely in the past. The original field
   is sampled only under a time integral, never at deterministic nodes. -/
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

def value (b : ScalarField Ω) (s d : ℝ) (ω : Ω) (y : ℝ) :=
  average (fun r => b r.toNNReal ω y) s d

lemma past (hp : PredictableField F b) (s : ℝ) :
    Measurable[((F s.toNNReal).prod (borel ℝ)).prod (borel ℝ)]
      (fun p : (Ω × ℝ) × ℝ => b (min p.2.toNNReal s.toNNReal) p.1.1 p.1.2) := by
  have hi := measurable_inclusion_predictable (𝓕:=F) (i:=s.toNNReal)
  let : MeasurableSpace Ω := F s.toNNReal
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let k := fun r : ℝ => (⟨min r.toNNReal s.toNNReal,mem_Iic.mpr (min_le_right _ _)⟩ : Iic s.toNNReal)
  have hk : Measurable k := (measurable_real_toNNReal.min measurable_const).subtype_mk
  have hg : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => b p.1.1 p.1.2 p.2) := hp
  exact hg.comp ((hi.comp ((hk.comp measurable_snd).prodMk measurable_fst.fst)).prodMk
    measurable_fst.snd)

theorem adapted (hp : PredictableField F b) (s d : ℝ) :
    Measurable[(F s.toNNReal).prod (borel ℝ)] (Function.uncurry (value b s d)) := by
  have he : Function.uncurry (value b s d) = fun p : Ω × ℝ =>
      (∫ r in Ioc (s-d) s, b (min r.toNNReal s.toNNReal) p.1 p.2) / d := by
    funext p
    apply congrArg (· / d)
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    rw [min_eq_left (Real.toNNReal_mono hr.2)]
  have ha := past hp s
  rw [he]
  let : MeasurableSpace Ω := F s.toNNReal
  exact (ha.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (s-d) s))).measurable.div
    measurable_const

lemma spatial (hp : PredictableField F b) (s d : ℝ) (ω : Ω) :
    Measurable (value b s d ω) := by
  have ha := adapted hp s d
  let : MeasurableSpace Ω := F s.toNNReal
  exact ha.comp (measurable_const.prodMk measurable_id)

lemma coeff (hp : PredictableField F b) (s : ℝ≥0) (ω : Ω) : Measurable (b s ω) := by
  have hm := slice_meas (show Tail.Pred F b from hp) ω
  have ha : Measurable (fun y => slice b ω (s,y)) := hm.comp (measurable_const.prodMk measurable_id)
  simpa [slice] using ha

lemma scalar (hp : PredictableField F b) (ω : Ω) (y : ℝ) :
    Measurable (fun r : ℝ => b r.toNNReal ω y) :=
  (slice_meas (show Tail.Pred F b from hp) ω).comp (measurable_id.prodMk measurable_const)

end OrderChain.Delayed
#check OrderChain.Delayed.adapted
#print axioms OrderChain.Delayed.adapted
#print axioms OrderChain.Delayed.scalar
