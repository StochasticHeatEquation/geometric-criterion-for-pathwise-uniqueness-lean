import PathReader22

open MeasureTheory ProbabilityTheory Filter Set Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.Group22.PathReader

/-- One Borel density reader on finite measures, with no path arguments. -/
def canonical (μ : FM) : ℝ → ℝ≥0 := reader (fun _ => μ)

theorem canonical_measurable : Measurable (fun p : FM × ℝ => canonical p.1 p.2) := by
  have h : Measurable (fun p : FM × ℝ => (fun _ : ℕ => p.1)) :=
    measurable_pi_iff.mpr fun _ => measurable_fst
  have e := reader_measurable.comp (h.prodMk (measurable_snd (α := FM) (β := ℝ)))
  unfold canonical
  simpa only [Function.comp_def, Function.uncurry] using e

theorem canonical_rn (μ : FM) :
    (fun y => (canonical μ y : ℝ≥0∞)) =ᵐ[volume] (μ : Measure ℝ).rnDeriv volume :=
  reader_rn (μ := μ) (u := fun _ => μ) tendsto_const_nhds

theorem canonical_density (μ : FM) (h : (μ : Measure ℝ) ≪ volume) :
    (μ : Measure ℝ) = Paths.densityMeasure (canonical μ) :=
  reader_density (μ := μ) (u := fun _ => μ) tendsto_const_nhds h

theorem canonical_at {s : ℝ≥0} {w : Trajectory} (hs : 0 < s) (hc : IsCadlag w) :
    fromPath s w = canonical (Function.leftLim w s) := by
  funext y
  have eq (n : ℕ) : cellRead n (samples s w) y =
      cellRead n (fun _ => Function.leftLim w s) y :=
    (cellRead_limit (samples_limit hs hc) n y).trans
      (cellRead_limit tendsto_const_nhds n y).symm
  unfold fromPath canonical reader
  simp_rw [eq]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω}

/-- A single product-a.e. equality to a Borel RN version, without an
external representative as a hypothesis. -/
theorem canonical_product (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) :
    ∀ᵐ z ∂(P.prod time).prod (volume : Measure ℝ),
      leftDensity X z.1.2.toNNReal z.1.1 z.2 =
        canonical (Function.leftLim (fun t => X t z.1.1) z.1.2.toNNReal) z.2 := by
  have h : ∀ᵐ z ∂P.prod time, leftDensity X z.2.toNNReal z.1 =
      canonical (Function.leftLim (fun t => X t z.1) z.2.toNNReal) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc,
      Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioi (a:=(0:ℝ))))]
      with z hw ht
    exact canonical_at (Real.toNNReal_pos.mpr ht) hw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
  exact congrFun hz z.2

/-- In the original PathData interface, the given density and the
reader agree in product measure without any additional condition. -/
theorem given_density [IsProbabilityMeasure P] {v : Paths.Field Ω} {α : ℝ} {μ : FM}
    (data : Paths.PathData P F α μ X v) :
    ∀ᵐ z ∂(P.prod time).prod (volume : Measure ℝ),
      leftDensity X z.1.2.toNNReal z.1.1 z.2 = v z.1.2.toNNReal z.1.1 z.2 := by
  have hle : F.predictable ≤ inferInstanceAs (MeasurableSpace (ℝ≥0 × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun _ h => (measurableSet_singleton _).prod (F.le ⊥ _ h))
      (fun i _ h => measurableSet_Ioi.prod (F.le i _ h))
  have ht : Measurable[(inferInstance : MeasurableSpace (Ω × ℝ)), F.predictable]
      (fun z : Ω × ℝ => (z.2.toNNReal,z.1)) :=
    ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst).mono le_rfl hle
  have mv : Measurable (fun z : (Ω × ℝ) × ℝ => v z.1.2.toNNReal z.1.1 z.2) :=
    Measurable.comp (show Measurable[F.predictable.prod (borel ℝ)]
        (fun z : (ℝ≥0 × Ω) × ℝ => v z.1.1 z.1.2 z.2) from data.predictable)
      (ht.prodMap (measurable_id (α := ℝ)))
  refine left_density_product data.adapted data.cadlag ?_ mv data.leftDensity
  · filter_upwards [data.leftDensity] with z hz
    rw [hz]
    exact withDensity_absolutelyContinuous _ _

end SHEUnified.Group22.PathReader

#check @SHEUnified.Group22.PathReader.canonical_measurable
#print axioms SHEUnified.Group22.PathReader.canonical_measurable
#check @SHEUnified.Group22.PathReader.canonical_rn
#print axioms SHEUnified.Group22.PathReader.canonical_rn
#check @SHEUnified.Group22.PathReader.canonical_density
#print axioms SHEUnified.Group22.PathReader.canonical_density
#check @SHEUnified.Group22.PathReader.canonical_at
#print axioms SHEUnified.Group22.PathReader.canonical_at
#check @SHEUnified.Group22.PathReader.canonical_product
#print axioms SHEUnified.Group22.PathReader.canonical_product
#check @SHEUnified.Group22.PathReader.given_density
#print axioms SHEUnified.Group22.PathReader.given_density
