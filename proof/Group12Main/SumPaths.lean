import Group12Main.SumComparison
/- Independent histories are used only to identify the one-time law.
   No hypothesis about the product filtration satisfying usual conditions
   is introduced. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Resolve Unified.Local18 Unified.Local17.Physical
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Branching
universe v w
variable {Ω : Type v} {Δ : Type w} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    {X : Paths.Process Ω} {Y : Paths.Process Δ} {μ ν δ : FM}
    {u : Paths.Field Ω} {v : Paths.Field Δ} {p : Parameters} {a j q γ : ℝ} {i : Option Stable.Index}


def jointF (F : Filtration ℝ≥0 m) (G : Filtration ℝ≥0 m') :
    Filtration ℝ≥0 (m.prod m') :=
  ⟨fun t => (F t).prod (G t),
    fun _ _ h => MeasurableSpace.prod_mono (F.mono h) (G.mono h),
    fun t => MeasurableSpace.prod_mono (F.le t) (G.le t)⟩

def plusX (X : Paths.Process Ω) (Y : Paths.Process Δ) : Paths.Process (Ω × Δ) :=
  fun t z => X t z.1 + Y t z.2

def plusU (u : Paths.Field Ω) (v : Paths.Field Δ) : Paths.Field (Ω × Δ) :=
  fun t z x => u t z.1 x + v t z.2 x

theorem measurable_fm_sum {S : Type*} [MeasurableSpace S] {x y : S → FM}
    (hx : Measurable x) (hy : Measurable y) : Measurable (fun z => x z + y z) :=
  ((measurable_subtypeVal.comp hx).add (measurable_subtypeVal.comp hy)).subtype_mk

theorem pred_map {π : Δ → Ω} (hπ : ∀ t, Measurable[G t, F t] π) :
    Measurable[G.predictable,F.predictable] (fun p : ℝ≥0 × Δ => (p.1,π p.2)) := by
  refine @measurable_generateFrom _ _ G.predictable _ _ ?_
  rintro _ (⟨A,ha,rfl⟩ | ⟨t,A,ha,rfl⟩)
  · exact MeasurableSpace.measurableSet_generateFrom (.inl ⟨π ⁻¹' A,ha.preimage (hπ ⊥),rfl⟩)
  · exact MeasurableSpace.measurableSet_generateFrom (.inr ⟨t,π ⁻¹' A,ha.preimage (hπ t),rfl⟩)

theorem pred_lift {π : Δ → Ω} (hπ : ∀ t, Measurable[G t, F t] π)
    (hu : Paths.PredictableField F.predictable u) :
    Paths.PredictableField G.predictable (fun t z y => u t (π z) y) := by
  exact hu.comp (((pred_map hπ).comp measurable_fst).prodMk measurable_snd)

theorem sum_pred (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField G.predictable v) :
    Paths.PredictableField (jointF F G).predictable (plusU u v) := by
  have a := pred_lift (G := jointF F G) (π := Prod.fst) (fun _ => measurable_fst) hu
  have b := pred_lift (G := jointF F G) (π := Prod.snd) (fun _ => measurable_snd) hv
  exact a.add b

theorem sum_density {x y : ℝ → ℝ≥0} (hx : Measurable x) :
    Paths.densityMeasure (fun z => x z + y z) =
      Paths.densityMeasure x + Paths.densityMeasure y := by
  have h : Measurable (fun t => (x t : ℝ≥0∞)) := by fun_prop
  unfold Paths.densityMeasure
  rw [← withDensity_add_left h]
  simp only [ENNReal.coe_add,Pi.add_def]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem sum_left (hu : RandomPaths P F a (fun _ => μ) X u)
    (hv : RandomPaths Q G a (fun _ => ν) Y v) :
    Paths.RepresentsLeft (P.prod Q) (plusX X Y) (plusU u v) := by
  let L := volume.restrict (Ioi (0:ℝ))
  have hp : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  have hq : MeasurePreserving Prod.snd (P.prod Q) Q := measurePreserving_snd
  have ht : ∀ᵐ t ∂L, 0 < t := ae_restrict_mem measurableSet_Ioi
  unfold Paths.RepresentsLeft
  filter_upwards [(hp.prod (MeasurePreserving.id L)).quasiMeasurePreserving.ae hu.leftDensity,
    (hq.prod (MeasurePreserving.id L)).quasiMeasurePreserving.ae hv.leftDensity,
    Measure.quasiMeasurePreserving_fst.ae (hp.quasiMeasurePreserving.ae hu.cadlag),
    Measure.quasiMeasurePreserving_fst.ae (hq.quasiMeasurePreserving.ae hv.cadlag),
    Measure.quasiMeasurePreserving_snd.ae ht] with z ex ey cx cy hz
  let t := z.2.toNNReal
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,Real.toNNReal_pos.mpr hz⟩
  have e : Function.leftLim (fun s => plusX X Y s z.1) t =
      Function.leftLim (fun s => X s z.1.1) t + Function.leftLim (fun s => Y s z.1.2) t :=
    tendsto_nhds_unique ((cx.add cy).tendsto_nhdsLT_leftLim t)
      ((cx.tendsto_nhdsLT_leftLim t).add (cy.tendsto_nhdsLT_leftLim t))
  rw [e,FiniteMeasure.toMeasure_add]
  change (Function.leftLim (fun s => X s z.1.1) t).toMeasure =
    Paths.densityMeasure (u t z.1.1) at ex
  change (Function.leftLim (fun s => Y s z.1.2) t).toMeasure =
    Paths.densityMeasure (v t z.1.2) at ey
  rw [ex,ey]
  exact (sum_density (y := v t z.1.2)
    (Increment.section_predictable hu.predictable t z.1.1)).symm

theorem sum_paths (hu : RandomPaths P F a (fun _ => μ) X u)
    (hv : RandomPaths Q G a (fun _ => ν) Y v) :
    RandomPaths (P.prod Q) (jointF F G) a (fun _ => μ+ν) (plusX X Y) (plusU u v) := by
  refine ⟨?_,?_,?_,?_,sum_pred hu.predictable hv.predictable,sum_left hu hv⟩
  · intro t
    change Measurable[(F t).prod (G t)] _
    exact @measurable_fm_sum _ ((F t).prod (G t)) (fun z => X t z.1) (fun z => Y t z.2)
      ((hu.adapted t).comp measurable_fst) ((hv.adapted t).comp measurable_snd)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu.initial,
      Measure.quasiMeasurePreserving_snd.ae hv.initial] with z ex ey using congrArg₂ (·+·) ex ey
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu.cadlag,
      Measure.quasiMeasurePreserving_snd.ae hv.cadlag] with z ex ey using ex.add ey
  · intro e
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hu.gaussian e),
      Measure.quasiMeasurePreserving_snd.ae (hv.gaussian e)] with z ex ey using ex.add ey

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem sum_fixed (hx : Fixed X P) (hy : Fixed Y Q) : Fixed (plusX X Y) (P.prod Q) := by
  intro t ht
  obtain ⟨x,mx,ex⟩ := hx t ht
  obtain ⟨y,my,ey⟩ := hy t ht
  refine ⟨fun z r => x z.1 r + y z.2 r, fun r =>
    ((mx r).comp measurable_fst).add ((my r).comp measurable_snd),?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ex,
    Measure.quasiMeasurePreserving_snd.ae ey] with z xx yy
  refine ⟨xx.1.add yy.1,?_⟩
  rw [plusX,FiniteMeasure.toMeasure_add,xx.2,yy.2]
  exact (sum_density xx.1.measurable).symm

end SHEUnified.Group12.Branching
end

#print axioms SHEUnified.Group12.Branching.sum_paths
#print axioms SHEUnified.Group12.Branching.sum_fixed
