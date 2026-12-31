import L08Weak.CMUpwardPast

/-! Adaptedness and the zero start for the normalized marked difference
follow from the selected one-way record on the completed history. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical Unified Unified.Local16 G23.JointLaw DotCM.Cells
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
universe w
variable {α : Index} {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous] {s h : ℝ≥0} {x c : ℝ}
    {ρ : Measure MarkedData} {r : Strong.Reader MarkedData} {μ : Strong.State}
    {w : MarkedData → ℝ} {L : Set MarkedData} {T : MarkedData → MarkedData}
    {hh : 0 < h} {hc : 1 < c}

open DotCM.Mix (originalZoom originalZoom_time)
open SHEClosed.Actual.Tight Unified.Local17
variable {γ : ℝ} {b : Strong.Fixed α.val} {K : Strong.Laws MarkedData} [IsMarkovKernel K]

theorem marked_adapted (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Prepared N ρ r μ w s hh x hc L T)
    (mw : Measurable[markPast N s] w) (k : ℝ) :
    Adapted (originalZoom F s hh) (relative N r μ s h k x w L T) := by
  intro v
  rw [originalZoom_time]
  let t := s+h*v
  let X := atState r μ t
  let Y := X ∘ oneWay L T
  have mx := state_known N (b:=b) ha hr μ t
  have md : Measurable[markPast N t] (delta w X Y) :=
    delta_meas (mw.mono (markPast_mono N (le_add_of_nonneg_right (by positivity))) le_rfl)
      mx (mx.comp (upward_known N p t))
  have mk : Measurable[markPast N t] (restricted w X Y) := md.subtype_mk
  exact (Physical.focus_meas h k x).comp (mk.comp (mark_known N t))

theorem marked_zero (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Prepared N ρ r μ w s hh x hc L T) (k : ℝ) :
    ∀ᵐ ω ∂P, relative N r μ s h k x w L T 0 ω = 0 := by
  obtain ⟨g,mg,hg,ht⟩ := p.config
  let X := atState r μ s
  have mx := state_known N (b:=b) ha hr μ s
  let A := TopologicalSpace.countableBasis Strong.State
  have ma := TopologicalSpace.isBasis_countableBasis Strong.State
  have ea (U : Set Strong.State) (hU : U ∈ A) :
      ∀ᵐ z ∂ρ, X (T z) ∈ U ↔ X z ∈ U := by
    let χ := (X ⁻¹' U).indicator (fun _ => (1:ℝ))
    have mχ : Measurable[markPast N s] χ :=
      measurable_const.indicator (mx (ma.isOpen hU).measurableSet)
    have hw := weight_unchanged N s hh x hc mg hg p.law.measurable ht mχ
    rw [p.original.map_eq] at hw
    filter_upwards [hw] with z hz
    by_cases hu : X (T z) ∈ U <;> by_cases hv : X z ∈ U <;> simp [χ,hu,hv] at hz ⊢
  have he := (ae_ball_iff (TopologicalSpace.countable_countableBasis Strong.State)).mpr ea
  rw [← p.original.map_eq] at he
  filter_upwards [ae_of_ae_map p.original.measurable.aemeasurable he] with ω heω
  have hv : X (oneWay L T (fullArray N .all ω)) = X (fullArray N .all ω) := by
    unfold oneWay
    split
    · by_contra hn
      obtain ⟨U,hU,hx,hsub⟩ := ma.exists_subset_of_mem_open
        (show X (T (fullArray N .all ω)) ∈ {X (fullArray N .all ω)}ᶜ from hn)
        isClosed_singleton.isOpen_compl
      exact hsub ((heω U hU).mp hx) rfl
    rfl
  simp only [relative,mul_zero,add_zero]
  rw [show restricted w X (X ∘ oneWay L T) (fullArray N .all ω) = 0 by
        apply Subtype.ext
        change delta w X (X ∘ oneWay L T) (fullArray N .all ω) = 0
        simp [delta,hv], Physical.focus_zero]

end DotCM.Gate
#check @DotCM.Gate.marked_adapted
#print axioms DotCM.Gate.marked_adapted
#check @DotCM.Gate.marked_zero
#print axioms DotCM.Gate.marked_zero
