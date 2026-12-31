import MeasureInputs

/- Use explicit delays to obtain a version measurable in time, space
and sample. The selected subsequence defining the upstream fixed-time
profile need not be chosen jointly in the terminal time. -/
open MeasureTheory Unified SheTheorem Set Filter SHEClosed.Actual SHEClosed.Conditional
open scoped NNReal ENNReal Topology
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {γ α : ℝ} {μ : FiniteMeasure ℝ}

noncomputable def tracedField (Y : Paths.Process Ω) (t x : ℝ) (w : Ω) :=
  (liminf (fun n : ℕ => let r := 1/((n:ℝ)+1)
     HeatStart.evolve (Y (t-r).toNNReal w) r x) atTop).toNNReal

theorem tracedMeas (Y : Paths.Process Ω) (me : ∀ t, Measurable (Y t))
    (cad : ∀ w, IsCadlag fun t => Y t w) :
    Measurable (fun p : (ℝ × ℝ) × Ω => tracedField Y p.1.1 p.1.2 p.2) := by
  let R (n : ℕ) := 1/((n:ℝ)+1)
  let f (n : ℕ) (p : (ℝ × ℝ) × Ω) :=
    HeatStart.evolve (Y (p.1.1-R n).toNNReal p.2) (R n) p.1.2
  have mf (n) : Measurable (f n) := by
    have h : Measurable (fun p : (ℝ × ℝ) × Ω => (p.2,p.1.1-R n)) :=
      measurable_snd.prodMk (measurable_fst.fst.sub_const _)
    have hp : 0 < R n := by unfold R; positivity
    have mh : Measurable (fun p : (ℝ × ℝ) × Ω =>
        (Y (p.1.1-R n).toNNReal p.2, p.1.2)) :=
      ((measurePathJoint Y me cad).comp h).prodMk measurable_fst.snd
    have z := (shiftedMeas hp).comp mh
    exact z
  have ml : Measurable (fun p => liminf (fun n => f n p) atTop) := Measurable.liminf mf
  exact measurable_real_toNNReal.comp ml

omit [IsProbabilityMeasure P] in
theorem tracedEq (ctr : centeredTrace P F μ X) {Y : Paths.Process Ω}
    (eq : ∀ᵐ w ∂P, ∀ t, Y t w = X t w) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    tracedField Y t x =ᵐ[P] profile X (Real.toNNReal_pos.mpr ht) x := by
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  let s := fun n => (t-r n).toNNReal
  have rp (n) : 0 < r n := by unfold r; positivity
  have rl : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have st (n) : s n < t.toNNReal := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ ht.le]
    unfold s
    rw [Real.coe_toNNReal']
    exact max_lt (sub_lt_self _ (rp n)) ht
  have sl : Tendsto s atTop (𝓝[<] t.toNNReal) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall st⟩
    have a := (tendsto_const_nhds (x:=t)).sub rl
    rw [sub_zero] at a
    exact ((show Continuous Real.toNNReal by fun_prop).tendsto t).comp a
  have hp := Real.toNNReal_pos.mpr ht
  obtain ⟨M,j,_⟩ := ctr _ hp x
  filter_upwards [eq,j.left,j.profile_ae hp,ae_all_iff.mpr (fun n => j.heat _ (st n))] with w ew lw pw bw
  have cv : Tendsto (fun n => HeatStart.evolve (Y (s n) w) (r n) x) atTop
      (𝓝 (profile X hp x w : ℝ)) := by
    rw [pw]
    refine ((lw.comp sl).const_add (HeatStart.evolve μ t.toNNReal x)).congr' ?_
    filter_upwards [rl.eventually (gt_mem_nhds ht)] with n hn
    simp only [Function.comp_apply]
    rw [ew,← bw n]
    unfold back
    rw [Real.coe_toNNReal _ ht.le,show (s n : ℝ) = t-r n from
      Real.coe_toNNReal _ (sub_nonneg.mpr hn.le),sub_sub_cancel]
  exact congrArg Real.toNNReal cv.liminf_eq |>.trans Real.toNNReal_coe


theorem densitySwap {v z : ℝ → Ω → ℝ≥0}
    (hv : Measurable (Function.uncurry v)) (hz : Measurable (Function.uncurry z))
    (he : ∀ᵐ w ∂P, Paths.densityMeasure (fun x => v x w) =
      Paths.densityMeasure (fun x => z x w)) :
    ∀ᵐ x ∂(volume : Measure ℝ), v x =ᵐ[P] z x := by
  apply (Measure.ae_ae_comm (p:=fun x w => v x w = z x w) (measurableSet_eq_fun hv hz)).mpr
  filter_upwards [he] with w hw
  have vf := hv.comp (measurable_prodMk_right (α:=ℝ) (y:=w))
  have zf := hz.comp (measurable_prodMk_right (α:=ℝ) (y:=w))
  have hf := (withDensity_eq_iff_of_sigmaFinite vf.coe_nnreal_ennreal.aemeasurable
    zf.coe_nnreal_ennreal.aemeasurable).mp hw
  exact hf.mono fun x hx => ENNReal.coe_injective hx

theorem traceDensity (path : Paths.WeakData P F α μ X u)
    (ctr : centeredTrace P F μ X) (hd : ∀ T : ℝ≥0, ∀ ht : 0 < T,
      ∀ᵐ w ∂P, (X T w : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x w)) :
    ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure ℝ), ∀ ht : 0 < p.1,
      (fun w => u p.1.toNNReal w p.2) =ᵐ[P] profile X (Real.toNNReal_pos.mpr ht) p.2 := by
  obtain ⟨Y,my,cy,ey⟩ := cadlag_version P X (fun _ => path.adapted.measurable) path.cadlag
  have he := (SHEClosed.Joint.left_iff_current (fun _ => path.adapted.measurable)
    path.cadlag).mp path.leftDensity
  have hu : Measurable (fun z : (ℝ × ℝ) × Ω => u z.1.1.toNNReal z.2 z.1.2) :=
    (Measurable.mono path.predictable (MeasurableSpace.prod_mono (predictable_le_ambient F)
      le_rfl) le_rfl).comp (show Measurable (fun z : (ℝ × ℝ) × Ω =>
        ((z.1.1.toNNReal, z.2),z.1.2)) by fun_prop)
  have h : ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure ℝ), 0 < p.1 →
      (fun w => u p.1.toNNReal w p.2) =ᵐ[P] tracedField Y p.1 p.2 := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · have hh := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hh] with t h
      by_cases ht : 0 < t
      · have hp := Real.toNNReal_pos.mpr ht
        have hv : Measurable (fun p : ℝ × Ω => u t.toNNReal p.2 p.1) :=
          hu.comp (show Measurable (fun p : ℝ × Ω => ((t,p.1),p.2)) by fun_prop)
        have hm : Measurable (Function.uncurry (profile X hp)) :=
          (profile_measurable path.adapted hp).mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
        have heq := densitySwap (v:=fun x w => u t.toNNReal w x) (z:=profile X hp) (P:=P)
          hv hm (by filter_upwards [h ht,hd _ hp] with w h1 h2 using h1.symm.trans h2)
        exact heq.mono fun x hx _ => EventuallyEq.trans hx (tracedEq ctr ey ht x).symm
      · exact Eventually.of_forall fun _ h' => (ht h').elim
    · have ms := measurable_measure_prodMk_left (ν:=P)
        (measurableSet_eq_fun hu (tracedMeas Y my cy)).compl
      simp only [EventuallyEq,ae_iff]
      exact (measurableSet_lt (measurable_const (a:=(0:ℝ))) (measurable_fst (α:=ℝ) (β:=ℝ))).himp
        (measurableSet_eq_fun ms (measurable_const (a:=(0:ℝ≥0∞))))
  exact h.mono fun p hp ht => (hp ht).trans (tracedEq ctr ey ht p.2)

theorem traceFirst (path : Paths.WeakData P F α μ X u)
    (ctr : centeredTrace P F μ X) (hd : ∀ T : ℝ≥0, ∀ ht : 0 < T,
      ∀ᵐ w ∂P, (X T w : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x w)) :
    firstMomentInput P F X u := by
  intro a ha
  filter_upwards [traceDensity path ctr hd] with p h hp
  have ht := ha.trans hp
  have st : a.toNNReal < p.1.toNNReal := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ ha.le,Real.coe_toNNReal _ ht.le]
    exact hp
  have eq : (fun w => (u p.1.toNNReal w p.2 : ℝ)) =ᵐ[P]
      fun w => (profile X (Real.toNNReal_pos.mpr ht) p.2 w : ℝ) :=
    (h ht).mono fun _ hw => congrArg NNReal.toReal hw
  obtain ⟨i,e⟩ := traceProjection path.adapted ctr (Real.toNNReal_pos.mpr ht) st p.2
  refine ⟨i.congr eq.symm,(condExp_congr_ae eq).trans ?_⟩
  unfold back at e
  rw [Real.coe_toNNReal _ ha.le,Real.coe_toNNReal _ ht.le] at e
  exact e

variable [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

theorem gaussianFirst (h : Gaussian.WeakSolution W γ μ X u) :
    firstMomentInput P F X u :=
  traceFirst h.paths (gaussianCenteredTrace h) (fun _ ht => gaussian_density h ht)

theorem stableFirst (h : Stable.LocalWeakSolution D γ μ X u) :
    firstMomentInput P F X u :=
  traceFirst h.paths (stableCenteredTrace h) (fun _ ht => stable_density h ht)

end CriticalGeometry
