import Unified.Theory14.SourceSlice

open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source

variable {D : Finset ℤ} {B C : Set Raw}

/-- A simultaneous observation of all sites, with no completion. -/
def panel (D : Finset ℤ) (B : Set Raw) (ω : Space D) (i : ↥D) := slice B (ω i)

theorem panel_meas (D : Finset ℤ) (mb : MeasurableSet B) : Measurable (panel D B) :=
  measurable_pi_iff.mpr fun i => (slice_meas _ mb).comp (measurable_pi_apply i)

theorem panel_independent (D : Finset ℤ) (δ : Measure Raw) [SigmaFinite δ]
    (mb : MeasurableSet B) (mc : MeasurableSet C) (hd : Disjoint B C) :
    IndepFun (panel D B) (panel D C) (law D δ) := by
  let μ := cloudLaw δ
  let f := slice B
  let g := slice C
  have mf : Measurable f := slice_meas _ mb
  have mg : Measurable g := slice_meas _ mc
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance
  let H (x : Cloud) := (f x,g x)
  have mh : Measurable H := mf.prodMk mg
  have hh : μ.map H = (μ.map f).prod (μ.map g) :=
    (slice_independent δ mb mc hd).map_prod_eq_prod_map_map mf.aemeasurable mg.aemeasurable
  let e := MeasurableEquiv.arrowProdEquivProdArrow (Measure Raw) (Measure Raw) ↥D
  have he := measurePreserving_arrowProdEquivProdArrow (Measure Raw) (Measure Raw) ↥D
    (fun _ => μ.map f) (fun _ => μ.map g)
  have coord {X : Type} [MeasurableSpace X] {k : Cloud → X} (mk : Measurable k) :
      (law D δ).map (fun ω i => k (ω i)) = Measure.pi (fun _ : ↥D => μ.map k) :=
    Measure.pi_map_pi (μ := fun _ : ↥D => μ) (f := fun _ => k) (fun _ => mk.aemeasurable)
  apply (indepFun_iff_map_prod_eq_prod_map_map (panel_meas D mb).aemeasurable
    (panel_meas D mc).aemeasurable).mpr
  change (law D δ).map (e ∘ (fun ω : Space D => fun i => H (ω i))) =
    ((law D δ).map (fun ω i => f (ω i))).prod ((law D δ).map (fun ω i => g (ω i)))
  have mv : Measurable (fun ω : Space D => fun i => H (ω i)) :=
    measurable_pi_iff.mpr fun i => mh.comp (measurable_pi_apply i)
  rw [← Measure.map_map e.measurable mv,coord mh,coord mf,coord mg,hh]
  exact he.map_eq

def past (s : ℝ≥0) : Set Raw := {p | p.1 ≤ s}

theorem past_meas (s : ℝ≥0) : MeasurableSet (past s) :=
  measurableSet_le measurable_fst measurable_const

theorem panel_mono (D : Finset ℤ) (mb : MeasurableSet B) (h : B ⊆ C) :
    MeasurableSpace.comap (panel D B) inferInstance ≤
      MeasurableSpace.comap (panel D C) inferInstance := by
  have hm : Measurable (fun x : ↥D → Measure Raw => fun i => (x i).restrict B) := by
    apply measurable_pi_iff.mpr
    intro i
    apply Measure.measurable_of_measurable_coe
    intro S hs
    simp_rw [Measure.restrict_apply hs]
    exact (Measure.measurable_coe (hs.inter mb)).comp (measurable_pi_apply i)
  have he : panel D B = (fun x : ↥D → Measure Raw => fun i => (x i).restrict B) ∘ panel D C := by
    funext ω i
    simp [panel,slice,Measure.restrict_restrict mb,inter_eq_self_of_subset_left h]
  rw [he,← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

def history (D : Finset ℤ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Space D)) where
  seq s := MeasurableSpace.comap (panel D (past s)) inferInstance
  mono' _ _ h := panel_mono D (past_meas _) fun _ hp => le_trans hp h
  le' s := (panel_meas D (past_meas s)).comap_le

theorem adapted (i : ↥D) (s : ℝ≥0) :
    Measurable[history D s] (fun ω => (noise D i.val ω).restrict (past s)) := by
  rw [on_site i]
  have hm : Measurable[history D s] (panel D (past s)) := Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply i).comp hm

theorem future (D : Finset ℤ) (δ : Measure Raw) [SigmaFinite δ] (s : ℝ≥0) :
    Indep (history D s) (MeasurableSpace.comap (panel D (past s)ᶜ) inferInstance) (law D δ) :=
  panel_independent D δ (past_meas s) (past_meas s).compl disjoint_compl_right

theorem future_eval (δ : Measure Raw) [SigmaFinite δ] (i : ↥D) {s : ℝ≥0}
    (mb : MeasurableSet B) (hb : ∀ p ∈ B, s < p.1) :
    Indep (history D s) (MeasurableSpace.comap
      (fun ω => noise D i.val ω B) inferInstance) (law D δ) := by
  refine indep_of_indep_of_le (future D δ s) le_rfl ?_
  have hm : Measurable[MeasurableSpace.comap (panel D (past s)ᶜ) inferInstance]
      (panel D (past s)ᶜ) := Measurable.of_comap_le le_rfl
  have he : (fun ω => noise D i.val ω B) = fun ω => panel D (past s)ᶜ ω i B := by
    funext ω
    have hs : B ⊆ (past s)ᶜ := fun p hp => (hb p hp).not_ge
    rw [on_site i,panel,slice,Measure.restrict_apply mb,inter_eq_self_of_subset_left hs]
  rw [he]
  exact ((Measure.measurable_coe mb).comp ((measurable_pi_apply i).comp hm)).comap_le

end Unified.Theory14.Source
