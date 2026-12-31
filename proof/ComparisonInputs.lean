import OffBox

/- Applying both one-solution heat estimates to the same conditional error. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

attribute [local instance] rectangleProb slabTimeProb slabSpaceProb
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {h k l x α γ b ρ : ℝ}
    {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ}

omit [IsProbabilityMeasure P] in
theorem startMeas (px : Paths.PathData P F α μ X u) (k h l x : ℝ) :
    Measurable[F (l-400*h).toNNReal] (startState X k h l x) :=
  (atRight (g := fun ν => zoomState ν h k) (zoomJoint h k) x).comp (px.adapted _)

theorem bothMixedBounds (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : firstMomentInput P F X u) (my : firstMomentInput P F Y v)
    (lin : linearInput P F X Y u v α γ b k) :
    ∀ n, ∀ᵐ l ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x, ∀ᵐ w ∂P,
      max (sectionError P F X Y u v k n l x w) 0 ≤
        heatControl * mixedMoment (startState X k (scale n) l x w) ∧
      max (sectionError P F X Y u v k n l x w) 0 ≤
        heatControl * mixedMoment (startState Y k (scale n) l x w) := by
  obtain ⟨A,pA,ap⟩ := lin
  intro n
  filter_upwards [ap n,ae_restrict_mem measurableSet_Ioi] with l al hl
  filter_upwards [al] with x ax
  have hh := scalePos n
  have hu : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have st : (l-400*scale n).toNNReal ≤ l.toNNReal := Real.toNNReal_mono (by linarith)
  have sp : 0 < l := lt_trans (by positivity) (show 400*scale n < l from hl)
  let U := differenceField u v k (scale n) l x
  let H := heatField X Y k (scale n) l x
  have sign := signedHeightMean px py mx my hh sp k x
  have sx (w z) : |U w z| ≤ 2 * zoomHeight u (scale n) k l x w z + (-1) * U w z := by
    have a : 0 ≤ zoomHeight u (scale n) k l x w z := by unfold zoomHeight height; positivity
    have b : 0 ≤ zoomHeight v (scale n) k l x w z := by unfold zoomHeight height; positivity
    unfold U differenceField
    rw [abs_le]
    constructor <;> linarith
  have sy (w z) : |U w z| ≤ 2 * zoomHeight v (scale n) k l x w z + 1 * U w z := by
    have a : 0 ≤ zoomHeight u (scale n) k l x w z := by unfold zoomHeight height; positivity
    have b : 0 ≤ zoomHeight v (scale n) k l x w z := by unfold zoomHeight height; positivity
    unfold U differenceField
    rw [abs_le]
    constructor <;> linarith
  have e : rawError X Y u v l (scale n) k x =ᵐ[P]
      (fun w => ∫ z, boxError (scale n) x U H w z ∂rectangle) := by
    filter_upwards [(boxErrorIntegrable hh hu x ax.1 ax.2.1).prod_right_ae] with w i
    exact (integral_prod (boxError (scale n) x U H w) i).symm
  have a := individualRectangle (σ := -1) (by norm_num) st hh hu x (startMeas px k _ _ _)
    ax.1 ax.2.1 sx sign (earlyHeightMean mx hh hl k x)
  have d := individualRectangle (σ := 1) (by norm_num) st hh hu x (startMeas py k _ _ _)
    ax.1 ax.2.1 sy sign (earlyHeightMean my hh hl k x)
  filter_upwards [a,d,condExp_congr_ae (m := F (l-400*scale n).toNNReal) e] with w aw dw eq
  unfold sectionError
  rw [eq]
  exact ⟨max_le aw (mul_nonneg heatControlPos.le (mixedNonneg _)),
    max_le dw (mul_nonneg heatControlPos.le (mixedNonneg _))⟩

noncomputable def decayInput (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (u v : Paths.Field Ω) (α γ b k : ℝ) (X : Paths.Process Ω) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ᵐ l ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x, ∀ᵐ w ∂P,
    conditionalClock P F u v α γ b k (scale n) l x w ≤
      C * (1 + heatMoment (startState X k (scale n) l x w) 1)^(-10*α)

theorem offFromDecay (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v)
    (ha : 1 < α) (hg : 1/α ≤ γ) (hg' : γ < 1) (hb : 0 < b)
    {E : ℕ → ℝ → ℝ → Ω → ℝ} (clk : clockInput P F u v α γ b k E)
    (decay : decayInput P F u v α γ b k X)
    (mix : ∀ n, ∀ᵐ l ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x, ∀ᵐ w ∂P,
      max (E n l x w) 0 ≤ heatControl * mixedMoment (startState X k (scale n) l x w)) :
    offInput P X k E := by
  obtain ⟨A,ap,clock⟩ := clk
  obtain ⟨C,cp,d⟩ := decay
  have p := zero_lt_one.trans ha
  have g := (one_div_pos.mpr p).trans_le hg
  intro ε he
  obtain ⟨L,lp,target⟩ := mixedTail heatControlPos (show 0 < A * C^(1/α) by positivity) he
  refine ⟨L,lp,fun n => ?_⟩
  filter_upwards [clock n,d n,mix n] with l c e q
  filter_upwards [c,e,q] with x cx ex qx
  have pos : 0 ≤ᵐ[P] rawClock u v α γ b k (scale n) l x :=
    ae_of_all _ (rawClockIntegrable (P := P) pu pv ha g hg' hb (scalePos n) k l x).2
  filter_upwards [cx,ex,qx,condExp_nonneg (m := F (l-400*scale n).toNNReal) pos]
    with w cw ew qw pw miss
  let N := startState X k (scale n) l x w
  have z := heatMomentNonneg N 1
  rw [startWeight_eq]
  apply target _ _ _ z (heatMomentNonneg N _) qw _ miss
  refine cw.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pw ew
    (by positivity : 0 ≤ 1/α)) ap.le).trans_eq ?_)
  rw [Real.mul_rpow cp.le (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity : 0 ≤ 1 + heatMoment N 1),
    show -10*α*(1/α) = (-10:ℝ) by field_simp, mul_assoc]

theorem lowerKernel {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (y z : ℝ) :
    heatKernel 1 z ≤ 401 * Real.exp (y^2/798) * heatKernel (400+r) (y-z) := by
  have t : 0 < 400+r := by linarith [hr.1]
  have e : -(z^2)/(2*1) ≤ y^2/798 + -((y-z)^2)/(2*(400+r)) := by
    refine le_trans (b := y^2/798 + -((y-z)^2)/800) ?_ ?_
    · nlinarith [sq_nonneg (y + 399*z)]
    · refine add_le_add_right ?_ _
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg (y-z)) hr.1]
  have p : peak 1 ≤ 401 * peak (400+r) := by
    unfold peak
    rw [mul_one,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi)]
    have q : Real.sqrt (400+r) ≤ 401 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [hr.2]⟩
    rw [mul_comm (401:ℝ)]
    exact mul_le_mul_of_nonneg_left q (by positivity)
  rw [heatKernel,ite_eq_left zero_lt_one,heatKernel,ite_eq_left t]
  refine (mul_le_mul p (Real.exp_le_exp.mpr e) (Real.exp_pos _).le
    (by unfold peak; positivity)).trans_eq ?_
  rw [Real.exp_add]
  unfold peak
  ring

theorem lowerMean (ν : FiniteMeasure ℝ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (y : ℝ) :
    1 + heatMoment ν 1 ≤ 401 * Real.exp (y^2/798) *
      (1 + ∫ z, heatKernel (400+r) (y-z) ∂(ν : Measure ℝ)) := by
  have c : 1 ≤ Real.exp (y^2/798) := Real.one_le_exp (by positivity)
  rw [mul_add,mul_one,← integral_const_mul]
  refine add_le_add (by linarith) ?_
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    ((HeatStart.slice_integrable ν (by linarith [hr.1] : 0 < 400+r) y).const_mul _)
    (ae_of_all _ fun z => lowerKernel hr y z)

theorem descentTransfer (ν : FiniteMeasure ℝ) (ha : 1 < α)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (y : ℝ) :
    (1 + ∫ z, heatKernel (400+r) (y-z) ∂(ν : Measure ℝ)) ^ (-10*α) ≤
      401 ^ (10*α) * Real.exp (10*α*y^2/798) * (1 + heatMoment ν 1) ^ (-10*α) := by
  let M := 1 + ∫ z, heatKernel (400+r) (y-z) ∂(ν : Measure ℝ)
  let c := 401 * Real.exp (y^2/798)
  have mc : 0 < c := by unfold c; positivity
  have mp : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (integral_nonneg fun _ => heatKernel_nonneg _ _)
  have h := Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg zero_lt_one (heatMomentNonneg ν 1))
    (lowerMean ν hr y) (show -10*α ≤ 0 by linarith)
  have q : c ^ (10*α) = 401 ^ (10*α) * Real.exp (10*α*y^2/798) := by
    unfold c
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,← Real.exp_mul]
    ring_nf
  rw [← q]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  change M ^ (-10*α) ≤ c ^ (10*α) * (c*M) ^ (-10*α)
  rw [Real.mul_rpow mc.le mp.le,← mul_assoc,← Real.rpow_add mc,
    show 10*α + -10*α = 0 by ring,Real.rpow_zero,one_mul]

noncomputable def tiltedKernel (α : ℝ) (z : ℝ × ℝ) :=
  heatKernel 4 z.2 * Real.exp (10*α*z.2^2/798)

theorem tiltedIntegrable (ha : α ≤ 2) : Integrable (tiltedKernel α) slab := by
  have i : Integrable (heatKernel 8) := by
    simpa only [zero_sub,heatKernel_neg] using integrable_heatKernel_sub (by norm_num : (0:ℝ) < 8) 0
  have j : Integrable (fun p : ℝ × ℝ => peak 4 / peak 8 * heatKernel 8 p.2) slab :=
    (measurePreserving_snd (μ := slabTime)).integrable_comp_of_integrable
      (i.const_mul (peak 4 / peak 8))
  have c : Continuous (tiltedKernel α) :=
    ((continuous_heatKernel (by norm_num : (0:ℝ) < 4)).comp continuous_snd).mul
      (by fun_prop)
  apply j.mono' c.aestronglyMeasurable
  filter_upwards with z
  have e : -(z.2^2)/(2*4)+10*α*z.2^2/798 ≤ -(z.2^2)/(2*8) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg z.2)]
  unfold tiltedKernel
  rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le),
    heatKernel,ite_eq_left (by norm_num : (0:ℝ) < 4),heatKernel,
    ite_eq_left (by norm_num : (0:ℝ) < 8),mul_assoc,← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) (by positivity)).trans_eq ?_
  unfold peak
  field_simp

theorem clockMajorant {D : Ω → ℝ} {M : ℝ × ℝ → ℝ} {t : ℝ≥0}
    {R : Ω → ℝ × ℝ → ℝ}
    (mD : Measurable[F t] D) (iD : Integrable D P) (iM : Integrable M slab)
    (iR : Integrable (Function.uncurry R) (P.prod slab))
    (test : ∀ᵐ z ∂slab, ∀ A, MeasurableSet[F t] A →
      (∫ w in A, R w z ∂P) ≤ M z * ∫ w in A, D w ∂P) :
    ∀ᵐ w ∂P, P[slabIntegral R | F t] w ≤ (∫ z, M z ∂slab) * D w := by
  have : SFinite slab := by unfold slab; infer_instance
  let J := ∫ z, M z ∂slab
  have i : Integrable (slabIntegral R) P := iR.integral_prod_left
  have j : Integrable (fun w => J * D w) P := iD.const_mul _
  have m : Measurable[F t] (fun w => J * D w) := measurable_const.mul mD
  have bound : ∀ A, MeasurableSet[F t] A →
      (∫ w in A, (slabIntegral R - (fun w => J * D w)) w ∂P) ≤ 0 := by
    intro A ma
    rw [integral_sub' i.integrableOn j.integrableOn,integral_const_mul,sub_nonpos]
    have ia := iR.mono_measure (Measure.prod_mono
      (show P.restrict A ≤ P from Measure.restrict_le_self) le_rfl)
    unfold J slabIntegral
    erw [integral_integral_swap ia,← integral_mul_const]
    exact integral_mono_ae ia.integral_prod_right (iM.mul_const _) (test.mono fun z e => e A ma)
  filter_upwards [conditionalSign (i.sub j) bound,condExp_sub i j (F t)] with w le eq
  rw [eq,Pi.sub_apply,condExp_of_stronglyMeasurable (F.le t) m.stronglyMeasurable j] at le
  exact sub_nonpos.mp le

noncomputable def active (I : Ω → ℝ × ℝ → ℝ) (γ b : ℝ) (z : ℝ × ℝ) : Set Ω :=
  {w | I w z ≤ b^(-1/(1-γ))}

theorem cappedClock {f g I : ℝ × ℝ → ℝ} (pf : ∀ z, 0 ≤ f z) (pg : ∀ z, 0 ≤ g z)
    (choice : ∀ z, I z ≤ max (f z) (g z))
    (hb : 0 < b) (ha : 1 < α) (hg : 0 < γ) (hg' : γ < 1)
    {z : ℝ × ℝ} (hz : z.1 ∈ Icc (0:ℝ) 1) :
    intensity α γ b f g z ≤ envelope (kernelFactor α γ b) z *
      (if I z ≤ b^(-1/(1-γ)) then (1:ℝ) else 0) := by
  split
  next =>
    exact (pointClock (pf z) (pg z) hb ha hg hg' hz z.2).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (kernelFactorPos _ _ hb).le
        (heatKernel_nonneg _ _)))
  next hn =>
    have q := (truncatedResidual (pf z) (pg z) hb hg hg').2.2
    rw [ite_eq_right (fun e => hn ((choice z).trans e.2))] at q
    unfold intensity
    rw [q.antisymm (abs_nonneg _), Real.zero_rpow (by linarith : α ≠ 0),mul_zero,mul_zero]

theorem intensityIntegrable {f g : Ω → ℝ × ℝ → ℝ}
    (mf : Measurable (Function.uncurry f)) (mg : Measurable (Function.uncurry g))
    (pf : ∀ w z, 0 ≤ f w z) (pg : ∀ w z, 0 ≤ g w z)
    (hb : 0 < b) (ha : 1 < α) (hg : 0 < γ) (hg' : γ < 1) :
    Integrable (Function.uncurry (fun w => intensity α γ b (f w) (g w))) (P.prod slab) := by
  have : SFinite slab := by unfold slab; infer_instance
  have a : Measurable (fun p : Ω × ℝ × ℝ => heatKernel (4-2*p.2.1) p.2.2) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    · fun_prop
    · exact measurable_const
  have d := (mf.pow_const γ).sub (mg.pow_const γ)
  have z := (measurable_const (a := b)).min (d.div (mf.sub mg))
  have mR : Measurable (Function.uncurry (fun w => intensity α γ b (f w) (g w))) :=
    (a.pow_const α).mul ((continuous_abs.measurable.comp (d.sub (z.mul (mf.sub mg)))).pow_const α)
  refine ((measurePreserving_snd (μ := P)).integrable_comp_of_integrable
      (envelopeIntegrable (kernelFactor α γ b))).mono' mR.aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae
    (show ∀ᵐ z ∂slab, z.1 ∈ Icc (0:ℝ) 1 from
      (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae
        (ae_restrict_mem measurableSet_Icc))] with z h
  have p : 0 ≤ intensity α γ b (f z.1) (g z.1) z.2 :=
    mul_nonneg (Real.rpow_nonneg (heatKernel_nonneg _ _) _) (by positivity)
  exact (Real.norm_of_nonneg p).trans_le ((pointClock (pf _ _) (pg _ _) hb ha hg hg' h z.2.2).trans
    (mul_le_of_le_one_right (mul_nonneg (kernelFactorPos _ _ hb).le (heatKernel_nonneg _ _))
      (min_le_left _ _)))

/-- The low-height estimate is for a single restarted solution. Deriving
it from bridge descent requires the conditional zoom law. -/
noncomputable def lowInput (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (α γ b k : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ n, ∀ᵐ l ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x, ∀ᵐ z ∂slab,
    ∀ᵐ w ∂P,
      P[(active (zoomHeight u (scale n) k l x) γ b z).indicator (fun _ => (1:ℝ)) |
        F (l-400*scale n).toNNReal] w ≤
          A * (1 + ∫ y, heatKernel (400+z.1) (z.2-y)
            ∂(startState X k (scale n) l x w : Measure ℝ)) ^ (-10*α)

theorem decayWeight {N : Ω → FiniteMeasure ℝ} {t : ℝ≥0} (ha : 1 < α)
    (mN : Measurable[F t] N) :
    let D := fun w => (1 + heatMoment (N w) 1)^(-10*α)
    Measurable[F t] D ∧ Integrable D P ∧ ∀ w, 0 ≤ D w := by
  have m : Measurable[F t] (fun w => (1 + heatMoment (N w) 1)^(-10*α)) :=
    (measurable_const.add ((heatMomentMeas zero_lt_one).comp mN)).pow_const _
  have p (w) := heatMomentNonneg (N w) 1
  have q (w) := Real.rpow_nonneg (add_nonneg zero_le_one (p w)) (-10*α)
  refine ⟨m,(integrable_const 1).mono' ((m.mono (F.le t) le_rfl).aestronglyMeasurable) ?_,q⟩
  filter_upwards with w
  rw [Real.norm_of_nonneg (q w)]
  simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ 1 + heatMoment (N w) 1 from le_add_of_nonneg_right (p w)) (by linarith : -10*α ≤ 0)

set_option maxHeartbeats 500000 in
theorem lowToDecay {Z : Paths.Process Ω} {i : Paths.Field Ω} (path : Paths.PathData P F α μ Z i)
    (pu : Paths.PredictableField F.predictable u) (pv : Paths.PredictableField F.predictable v)
    (ha : 1 < α) (ha' : α ≤ 2) (hg : 1 / α ≤ γ) (hg' : γ < 1) (hb : 0 < b)
    (low : lowInput P F Z i α γ b k) (side : i = u ∨ i = v) :
    decayInput P F u v α γ b k Z := by
  have : SFinite slab := by unfold slab; infer_instance
  obtain ⟨A,pA,a⟩ := low
  let K := kernelFactor α γ b
  have pk : 0 < K := kernelFactorPos _ _ hb
  let M (z : ℝ × ℝ) := K * A * 401^(10*α) * tiltedKernel α z
  have iM : Integrable M slab := (tiltedIntegrable ha').const_mul _
  have pM : 0 ≤ ∫ z, M z ∂slab := integral_nonneg fun z =>
    mul_nonneg (by positivity) (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le)
  refine ⟨(∫ z, M z ∂slab) + 1,by linarith,fun n => ?_⟩
  filter_upwards [a n] with l al
  filter_upwards [al] with x ax
  let f := zoomHeight u (scale n) k l x
  let g := zoomHeight v (scale n) k l x
  let I := zoomHeight i (scale n) k l x
  let N := startState Z k (scale n) l x
  let t := (l-400*scale n).toNNReal
  let D := fun w => (1 + heatMoment (N w) 1)^(-10*α)
  let R := fun w => intensity α γ b (f w) (g w)
  have pf (w z) : 0 ≤ f w z := by unfold f zoomHeight height; exact mul_nonneg (Real.rpow_nonneg (scalePos n).le _) (by positivity)
  have pg (w z) : 0 ≤ g w z := by unfold g zoomHeight height; exact mul_nonneg (Real.rpow_nonneg (scalePos n).le _) (by positivity)
  have choice (w z) : I w z ≤ max (f w z) (g w z) := by
    rcases side with rfl|rfl
    · exact le_max_left _ _
    exact le_max_right _ _
  have pγ := (one_div_pos.mpr (zero_lt_one.trans ha)).trans_le hg
  have ir : Integrable (Function.uncurry R) (P.prod slab) :=
    intensityIntegrable (zoomHeightMeasurable pu _ _ _ _) (zoomHeightMeasurable pv _ _ _ _)
      pf pg hb ha pγ hg'
  obtain ⟨md,id,pd⟩ := decayWeight (P := P) ha (startMeas path k (scale n) l x)
  have bound : ∀ᵐ w ∂P, P[slabIntegral R | F t] w ≤ (∫ z, M z ∂slab) * D w := by
    refine clockMajorant md id iM ir ?_
    filter_upwards [ax,ir.prod_left_ae,(Measure.quasiMeasurePreserving_fst
      (ν := (volume : Measure ℝ))).ae (show ∀ᵐ r ∂slabTime, r ∈ Icc 0 1 from
        ae_restrict_mem measurableSet_Icc)] with z e j zr
    intro S hs
    let J := (active I γ b z).indicator (fun _ => (1:ℝ))
    have mi : Measurable (fun w => I w z) :=
      (zoomHeightMeasurable path.predictable (scale n) k l x).comp (measurable_id.prodMk measurable_const)
    have ij : Integrable J P := (integrable_const _).indicator (measurableSet_le mi measurable_const)
    have C : 0 ≤ envelope K z := mul_nonneg pk.le (heatKernel_nonneg _ _)
    have test : (∫ w in S, R w z ∂P) ≤ envelope K z * ∫ w in S, J w ∂P := by
      rw [← integral_const_mul]
      refine integral_mono j.integrableOn (ij.const_mul _).integrableOn fun w => ?_
      simpa only [J,active,indicator_apply,mem_ofPred_eq] using
        cappedClock (pf w) (pg w) (choice w) hb ha pγ hg' zr
    refine test.trans ?_
    rw [← setIntegral_condExp (F.le t) ij hs,← integral_const_mul,← integral_const_mul]
    refine integral_mono_ae (integrable_condExp.const_mul _).integrableOn
      (id.const_mul _).integrableOn ?_
    filter_upwards [ae_restrict_of_ae e] with w ew
    have h := ew.trans (mul_le_mul_of_nonneg_left (descentTransfer (N w) ha zr z.2) pA.le)
    refine (mul_le_mul_of_nonneg_left h C).trans_eq ?_
    change K * heatKernel 4 z.2 * (A * ((401:ℝ)^(10*α) * Real.exp (10*α*z.2^2/798) *
      D w)) = M z * D w
    unfold M tiltedKernel
    ring
  exact bound.mono fun w e => e.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (pd w))

/-- Both off-box estimates follow from single-solution heat and low-height
estimates and the linear witness. No bound on a conditional error is an input. -/
theorem pairFromDescent (ha : 1 < α) (ha' : α ≤ 2) (hg : 1 / α ≤ γ) (hg' : γ < 1)
    (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : firstMomentInput P F X u) (my : firstMomentInput P F Y v)
    (hb : 0 < b)
    (dx : lowInput P F X u α γ b (SHEClosed.Joint.scaling α γ))
    (dy : lowInput P F Y v α γ b (SHEClosed.Joint.scaling α γ))
    (lin : linearInput P F X Y u v α γ b (SHEClosed.Joint.scaling α γ))
    (rigid : rigidityInput P F Φ X Y u v γ (SHEClosed.Joint.scaling α γ) ρ) :
    pairEstimates P F Φ X Y u v α γ ρ := by
  let k := SHEClosed.Joint.scaling α γ
  have clk : clockInput P F u v α γ b k (sectionError P F X Y u v k) :=
    clockFromSections px.predictable py.predictable ha hg hg' hb
      (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => EventuallyEq.rfl) lin
  have mix := bothMixedBounds px py mx my lin
  have dl := lowToDecay px px.predictable py.predictable ha ha' hg hg' hb dx (.inl rfl)
  have dr := lowToDecay py px.predictable py.predictable ha ha' hg hg' hb dy (.inr rfl)
  refine ⟨⟨b,hb,lin⟩,offFromDecay px.predictable py.predictable ha hg hg' hb clk dl ?_,
    offFromDecay px.predictable py.predictable ha hg hg' hb clk dr ?_,rigid⟩
  · exact fun n => (mix n).mono fun _ e => e.mono fun _ h => h.mono fun _ p => p.1
  exact fun n => (mix n).mono fun _ e => e.mono fun _ h => h.mono fun _ p => p.2

noncomputable def singleInputs (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (μ : FiniteMeasure ℝ) (Φ : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (α γ ρ : ℝ) : Prop :=
  let k := SHEClosed.Joint.scaling α γ
  massInput P μ X ∧ variationInput P μ X ∧ restartInput P F Φ X k ρ ∧
    weightFamily P X k ρ ∧ firstMomentInput P F X u ∧
    ∀ b : ℝ, 0 < b → lowInput P F X u α γ b k

noncomputable def comparisonInputs (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω)
    (α γ ρ : ℝ) : Prop :=
  let k := SHEClosed.Joint.scaling α γ
  (∃ b : ℝ, 0 < b ∧ linearInput P F X Y u v α γ b k) ∧
    rigidityInput P F Φ X Y u v γ k ρ

theorem criticalFromInputs (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1 / α ≤ γ) (hg' : γ < 1) (hr : 0 < ρ) (hr' : ρ < 1/2)
    (hμ : μ ≠ 0) (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (dim : 1 - 2 * ρ ≤ (3 - α) / (α * (1 - γ)) - 1)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (sx : singleInputs P F μ Φ X u α γ ρ) (sy : singleInputs P F μ Φ Y v α γ ρ)
    (tests : comparisonInputs P F Φ X Y u v α γ ρ) :
    ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
  obtain ⟨mx,vx,rx,wx,hx,dx⟩ := sx
  obtain ⟨my,vy,ry,wy,hy,dy⟩ := sy
  obtain ⟨⟨b,hb,lin⟩,rigid⟩ := tests
  have pair := pairFromDescent ha ha' hg hg' px py hx hy hb (dx b hb) (dy b hb) lin rigid
  exact criticalBySections ha ha' hg hg' hr hr' hμ px py dim mΦ dom mx my vx vy rx ry wx wy pair

universe w

/-- Original Gaussian pathwise-uniqueness predicate, conditional on the
remaining one-solution and same-white-noise estimates. -/
theorem gaussianFromInputs (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (hμ : μ ≠ 0)
    (dim : 1 - 2 * ρ ≤ (3 - 2) / (2 * (1 - γ)) - 1)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (marginal : ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (W : WhiteNoise Q G)
      {A : Paths.Process S} {a : Paths.Field S}, Gaussian.Solution W γ μ A a →
        singleInputs Q G μ Φ A a 2 γ ρ)
    (compare : ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (W : WhiteNoise Q G)
      {A B : Paths.Process S} {a b : Paths.Field S},
      Gaussian.Solution W γ μ A a → Gaussian.Solution W γ μ B b →
        comparisonInputs Q G Φ A B a b 2 γ ρ) :
    Gaussian.PathwiseUnique.{w} γ μ := by
  intro S mS Q iQ G r c W A B a b ha hb
  have sx := marginal W ha
  have sy := marginal W hb
  have pair := compare W ha hb
  exact criticalFromInputs (by norm_num : (1:ℝ) < 2) le_rfl hg hg' hr hr' hμ ha.paths hb.paths
    dim mΦ dom sx sy pair

/-- Original stable pathwise-uniqueness predicate, with the same marked PRM
in the comparison. The theorem also supplies the equivalent nonlocal formulation. -/
theorem stableFromInputs (a : Stable.Index) (hg : 1 / a.val ≤ γ) (hg' : γ < 1)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (hμ : μ ≠ 0)
    (dim : 1 - 2 * ρ ≤ (3 - a.val) / (a.val * (1 - γ)) - 1)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (marginal : ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (D : Stable.MarkedPRM a Q G)
      {A : Paths.Process S} {u : Paths.Field S}, Stable.LocalSolution D γ μ A u →
        singleInputs Q G μ Φ A u a.val γ ρ)
    (compare : ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (D : Stable.MarkedPRM a Q G)
      {A B : Paths.Process S} {u v : Paths.Field S},
      Stable.LocalSolution D γ μ A u → Stable.LocalSolution D γ μ B v →
        comparisonInputs Q G Φ A B u v a.val γ ρ) :
    Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false := by
  suffices z : Stable.SameNoise.{w} a γ μ true from ⟨z,(Stable.sameNoise_iff a γ μ).mp z⟩
  intro S mS Q iQ G r c D A B u v ha hb
  simp only [ite_true] at ha hb
  have sx := marginal D ha
  have sy := marginal D hb
  have pair := compare D ha hb
  exact criticalFromInputs a.property.1 a.property.2.le hg hg' hr hr' hμ ha.paths hb.paths
    dim mΦ dom sx sy pair

end CriticalGeometry
