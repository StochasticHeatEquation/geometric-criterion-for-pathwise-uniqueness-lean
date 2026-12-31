import BoundaryLimit
import MeasureInputs
import Actual.FullSolution

/-!
Original component defect-decay-proof. The input from local-error is only
the nonnegativity of the actual conditional defect. All spatial and temporal
integrability estimates here are at a fixed scale. Their constants need
not be bounded as the scale tends to zero.
-/
noncomputable section
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry.L40

set_option maxHeartbeats 1800000
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FM} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {Φ : FM → ℝ} {α γ ρ k a b h l : ℝ}

/-- The exact conditional defect of local-error at physical coordinates (s,x). -/
def localDefect (P : Measure Ω) (F : Filtration ℝ≥0 m) (Φ : FM → ℝ)
    (X Y : Paths.Process Ω) (k ρ h s x : ℝ) : Ω → ℝ :=
  defect P F (s-400*h).toNNReal ρ
    (fun w => Φ (zoomState (X (s+h).toNNReal w) h k x))
    (fun w => Φ (zoomState (Y (s+h).toNNReal w) h k x))
    (fun w => Φ (zoomState (X (s-400*h).toNNReal w) (402*h) k x))
    (fun w => Φ (zoomState (Y (s-400*h).toNNReal w) (402*h) k x))

theorem localDefect_eq (P : Measure Ω) (F : Filtration ℝ≥0 m) (Φ : FM → ℝ)
    (X Y : Paths.Process Ω) (k ρ h s x : ℝ) :
    localDefect P F Φ X Y k ρ h s x = zoomLoss P F Φ X Y k ρ h (s+2*h) x := by
  unfold localDefect zoomLoss atZoom
  rw [show s+2*h-402*h = s-400*h by ring, show s+2*h-h = s+h by ring]

def NonnegativeDefect (P : Measure Ω) (F : Filtration ℝ≥0 m) (Φ : FM → ℝ)
    (X Y : Paths.Process Ω) (k ρ : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ s : ℝ, 400*h < s → ∀ x : ℝ,
    0 ≤ᵐ[P] localDefect P F Φ X Y k ρ h s x

/-- The unscaled first moment bound is sufficient at each h. -/
def capAt (μ : FM) (k h : ℝ) : ℝ :=
  1 + (h^(-k-1/2) * (μ : Measure ℝ).real univ) * heatKernel 128 0

theorem observation (px : Paths.PathData P F α μ X u) (mx : massInput P μ X)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hh : 0 < h) (hl : h < l) (k x : ℝ) :
    Integrable (atZoom Φ X k h l x) P ∧
    (∫ w, atZoom Φ X k h l x w ∂P) ≤ capAt μ k h := by
  obtain ⟨im,bm⟩ := mx (l-h) (sub_pos.mpr hl)
  have mp : Measurable (atZoom Φ X k h l x) :=
    zoomApply (Y := X (l-h).toNNReal) px.adapted.measurable mf h k x
  have i := (integrable_const (μ := P) (1:ℝ)).add
    ((im.const_mul (h^(-k-1/2))).mul_const (heatKernel 128 0))
  have ub (w : Ω) : atZoom Φ X k h l x w ≤ capAt (X (l-h).toNNReal w) k h :=
    (dom (zoomState (X (l-h).toNNReal w) h k x)).2.trans (zoomWideMass _ hh k x)
  have j : Integrable (atZoom Φ X k h l x) P :=
    i.mono' mp.aestronglyMeasurable (ae_of_all _ fun w =>
      (Real.norm_of_nonneg (dom (zoomState (X (l-h).toNNReal w) h k x)).1).trans_le (ub w))
  refine ⟨j,(integral_mono j i ub).trans ?_⟩
  change (∫ w, (1:ℝ) + (h^(-k-1/2) * (X (l-h).toNNReal w : Measure ℝ).real univ) *
    heatKernel 128 0 ∂P) ≤ capAt μ k h
  rw [integral_add (integrable_const _) ((im.const_mul _).mul_const _),
    integral_const, probReal_univ, one_smul, integral_mul_const, integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bm (Real.rpow_nonneg hh.le _)) (heatKernel_nonneg _ _))

theorem areaAt (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hh : 0 < h) (hl : h < l) (k ρ : ℝ) :
    let C := capAt μ k h / h^ρ
    Integrable (fun x => weight x * zoomAffinity P Φ X Y k ρ h l x) ∧
    0 ≤ area P Φ X Y k ρ h l ∧
    area P Φ X Y k ρ h l ≤ (C+C) * ∫ x, weight x := by
  intro C
  let B := fun x => weight x * zoomAffinity P Φ X Y k ρ h l x
  have mb : Measurable B := weightTest.continuous.measurable.mul
    (leftSection (g := zoomAffinity P Φ X Y k ρ h) (zoomAffinityMeasurable px py mf k ρ h) l)
  have eq : capAt μ k h = C * h^ρ :=
    (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hh ρ).ne').symm
  have bound (x : ℝ) : 0 ≤ B x ∧ B x ≤ (C+C) * weight x := by
    obtain ⟨i,f⟩ := observation px mx mf dom hh hl k x
    obtain ⟨j,g⟩ := observation py my mf dom hh hl k x
    obtain ⟨p,r⟩ := affinityBound (ρ := ρ) i j
      (fun w => (dom (zoomState (X (l-h).toNNReal w) h k x)).1)
      (fun w => (dom (zoomState (Y (l-h).toNNReal w) h k x)).1) hh
      (f.trans_eq eq) (g.trans_eq eq)
    have w : 0 ≤ weight x := (Real.exp_pos _).le
    exact ⟨mul_nonneg w p, (mul_le_mul_of_nonneg_left r w).trans_eq (mul_comm _ _)⟩
  have i := (weight_integrable.const_mul (C+C)).mono' mb.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (bound x).1).trans_le (bound x).2)
  refine ⟨i,integral_nonneg fun x => (bound x).1,?_⟩
  rw [← integral_const_mul]
  exact integral_mono i (weight_integrable.const_mul _) fun x => (bound x).2

theorem areaBand (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hh : 0 < h) (ha : h < a) (b k ρ : ℝ) :
    IntegrableOn (area P Φ X Y k ρ h) (Icc a b) := by
  let C := capAt μ k h / h^ρ
  have m0 : Measurable (fun p : ℝ × ℝ => weight p.2 * zoomAffinity P Φ X Y k ρ h p.1 p.2) :=
    (weightTest.continuous.measurable.comp measurable_snd).mul
      (zoomAffinityMeasurable px py mf k ρ h)
  refine (integrable_const ((C+C) * ∫ x, weight x)).mono'
    (m0.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl
  obtain ⟨_,p,q⟩ := areaAt px py mx my mf dom hh (ha.trans_le hl.1) k ρ
  exact (Real.norm_of_nonneg p).trans_le q

/-- In particular the random variable inside the conditional expectation is in L¹. -/
theorem pairMoment (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hh : 0 < h) (hl : h < l) (k x : ℝ) :
    Integrable (fun w => Real.sqrt (atZoom Φ X k h l x w * atZoom Φ Y k h l x w)) P :=
  affinityIntegrable (observation px mx mf dom hh hl k x).1
    (observation py my mf dom hh hl k x).1
    (zoomNonneg dom _ _ _ _ _) (zoomNonneg dom _ _ _ _ _)

theorem pointDrop (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hh : 0 < h) (hl : 402*h < l) (k ρ x : ℝ) :
    Integrable (zoomLoss P F Φ X Y k ρ h l x) P ∧
    expectedLoss P F Φ X Y k ρ h l x / h^ρ =
      (402:ℝ)^ρ * (zoomAffinity P Φ X Y k ρ (402*h) l x - zoomAffinity P Φ X Y k ρ h l x) := by
  have hh' : 0 < 402*h := by positivity
  let z := fun w => Real.sqrt (atZoom Φ X k h l x w * atZoom Φ Y k h l x w)
  let Z := fun w => Real.sqrt (atZoom Φ X k (402*h) l x w * atZoom Φ Y k (402*h) l x w)
  let t := (l-402*h).toNNReal
  have iZ : Integrable Z P := pairMoment px py mx my mf dom hh' hl k x
  have ie : Integrable (P[z | F t]) P := integrable_condExp
  refine ⟨iZ.sub (ie.const_mul _),?_⟩
  change (∫ w, Z w - (402:ℝ)^ρ * P[z | F t] w ∂P) / h^ρ =
    (402:ℝ)^ρ * ((402*h)^(-ρ) * (∫ w, Z w ∂P) - h^(-ρ) * (∫ w, z w ∂P))
  rw [integral_sub iZ (ie.const_mul _),integral_const_mul,integral_condExp (F.le t),
    Real.rpow_neg hh'.le,Real.rpow_neg hh.le,Real.mul_rpow (by norm_num) hh.le]
  have hc : 0 < (402:ℝ)^ρ := by positivity
  have hp := (Real.rpow_pos_of_pos hh ρ).ne'
  field_simp

theorem localDrop (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (loc : NonnegativeDefect P F Φ X Y k ρ)
    (hh : 0 < h) (hu : h ≤ 1) (hl : 402*h < l) :
    let L := fun x => weight x * expectedLoss P F Φ X Y k ρ h l x
    let B := fun q => area P Φ X Y k ρ q l
    Integrable L ∧ 0 ≤ B h ∧ B h ≤ B (402*h) ∧
      (∫ x, L x) / h^ρ = (402:ℝ)^ρ * (B (402*h)-B h) := by
  intro L B
  let U := fun x => weight x * zoomAffinity P Φ X Y k ρ (402*h) l x
  let V := fun x => weight x * zoomAffinity P Φ X Y k ρ h l x
  have iU : Integrable U := (areaAt px py mx my mf dom (by positivity) hl k ρ).1
  obtain ⟨iV,pV,_⟩ := areaAt px py mx my mf dom hh (by linarith : h < l) k ρ
  have hp := Real.rpow_pos_of_pos hh ρ
  have hc : 0 < (402:ℝ)^ρ := by positivity
  have id (x : ℝ) : L x = h^ρ * ((402:ℝ)^ρ * (U x - V x)) := by
    have eq := (pointDrop px py mx my mf dom hh hl k ρ x).2
    unfold L U V
    rw [(div_eq_iff hp.ne').mp eq]
    ring
  have mono (x : ℝ) : V x ≤ U x := by
    have nn := loc h hh hu (l-2*h) (by linarith) x
    rw [localDefect_eq,sub_add_cancel] at nn
    have pos : 0 ≤ L x :=
      mul_nonneg (Real.exp_pos _).le (integral_nonneg_of_ae nn)
    rw [id x] at pos
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right pos hp) hc)
  have i : Integrable (fun x => U x - V x) := iU.sub iV
  refine ⟨((i.const_mul _).const_mul _).congr (ae_of_all _ fun x => (id x).symm),
    pV,integral_mono iV iU mono,?_⟩
  have eq : L = fun x => h^ρ * ((402:ℝ)^ρ * (U x - V x)) := funext id
  rw [eq,integral_const_mul,integral_const_mul,
    mul_div_cancel_left₀ _ hp.ne']
  exact congrArg (fun z => (402:ℝ)^ρ * z) (integral_sub (f := U) (g := V) iU iV)

/-- The cutoff is chosen once for the enlarged terminal interval. -/
theorem localAreaSequence (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (loc : NonnegativeDefect P F Φ X Y k ρ) (ha : 0 < a) (b : ℝ) :
    let L := stepLoss P F Φ X Y k ρ
    ∃ N : ℕ, let B := coarseArea P Φ X Y k ρ N
      (∀ n, IntegrableOn (B n) (Icc a (b+2))) ∧
      (∀ n, ∀ᵐ l ∂volume.restrict (Icc a (b+2)), 0 ≤ B n l) ∧
      (∀ n, ∀ᵐ l ∂volume.restrict (Icc a (b+2)), B (n+1) l ≤ B n l) ∧
      (∀ᶠ n in atTop, ∀ᵐ s ∂volume.restrict (Icc a b),
        (∫ x, weight x * L n s x) / scale n^ρ =
          (402:ℝ)^ρ * (B n (s+2*scale n) - B (n+1) (s+2*scale n))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (scalesSmall ha)
  have hu (n : ℕ) : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨N,fun n => areaBand px py mx my mf dom
    (mul_pos (by norm_num) (scalePos _)) (hN _ (le_max_right n N)) (b+2) k ρ,?_,?_,?_⟩
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl
    exact (areaAt px py mx my mf dom (mul_pos (by norm_num) (scalePos (max n N)))
      ((hN _ (le_max_right n N)).trans_le hl.1) k ρ).2.1
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl
    unfold coarseArea
    by_cases hn : N ≤ n
    · rw [max_eq_left hn,max_eq_left (show N ≤ n+1 by omega),scaleNext]
      exact (localDrop px py mx my mf dom loc (scalePos n) (hu n)
        ((hN n hn).trans_le hl.1)).2.2.1
    · rw [max_eq_right (show n ≤ N by omega),max_eq_right (show n+1 ≤ N by omega)]
  · filter_upwards [eventually_ge_atTop N] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    unfold coarseArea
    rw [max_eq_left hn,max_eq_left (show N ≤ n+1 by omega),scaleNext]
    have hl := shiftedTime n hs
    exact (localDrop px py mx my mf dom loc (scalePos n) (hu n)
      ((hN n hn).trans_le hl.1)).2.2.2

/-- Both the literal manuscript order of factors and the quotient form used downstream. -/
def Decay (P : Measure Ω) (F : Filtration ℝ≥0 m) (Φ : FM → ℝ)
    (X Y : Paths.Process Ω) (k ρ : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    let L := stepLoss P F Φ X Y k ρ
    (∀ᶠ n in atTop, 400*scale n < a ∧
      (∀ s ∈ Icc a b, Integrable (fun x => weight x * L n s x)) ∧
      (∀ s ∈ Icc a b, ∀ x : ℝ,
        Integrable (localDefect P F Φ X Y k ρ (scale n) s x) P ∧
        Integrable (fun w => Real.sqrt (atZoom Φ X k (scale n) (s+2*scale n) x w *
          atZoom Φ Y k (scale n) (s+2*scale n) x w)) P) ∧
      IntegrableOn (fun s => ∫ x, weight x * L n s x) (Icc a b)) ∧
    Tendsto (fun n => (∫ s in Icc a b, ∫ x, weight x * L n s x) / scale n^ρ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ s in Icc a b, ∫ x, weight x * scale n^(-ρ) *
      (∫ w, localDefect P F Φ X Y k ρ (scale n) s x w ∂P)) atTop (𝓝 0)

omit [IsProbabilityMeasure P] in
theorem orderFactors (a b k ρ : ℝ) (n : ℕ) :
    (∫ s in Icc a b, ∫ x, weight x * scale n^(-ρ) *
      (∫ w, localDefect P F Φ X Y k ρ (scale n) s x w ∂P)) =
    (∫ s in Icc a b, ∫ x, weight x * stepLoss P F Φ X Y k ρ n s x) / scale n^ρ := by
  have e (s x : ℝ) :
      weight x * scale n^(-ρ) * (∫ w, localDefect P F Φ X Y k ρ (scale n) s x w ∂P) =
      (weight x * stepLoss P F Φ X Y k ρ n s x) / scale n^ρ := by
    rw [localDefect_eq, Real.rpow_neg (scalePos n).le, div_eq_mul_inv]
    unfold stepLoss expectedLoss
    ring
  simp_rw [e, integral_div]

theorem decayOfLocal (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (loc : NonnegativeDefect P F Φ X Y k ρ) :
    Decay P F Φ X Y k ρ := by
  intro a b ha ab
  obtain ⟨N,ib,pos,mono,tel⟩ := localAreaSequence px py mx my mf dom loc ha b
  let D := fun n s => ∫ x, weight x * stepLoss P F Φ X Y k ρ n s x
  obtain ⟨M,am,pm,bm⟩ := defectTransport (D := D) (ρ := ρ) ab.le ib pos mono tel
  have lim : Tendsto (fun n => (∫ s in Icc a b, D n s) / scale n^ρ) atTop (𝓝 0) :=
    defectDecay am pm bm
  refine ⟨?_,lim,?_⟩
  · have it := lossTransportIntegrable (ρ := ρ) (L := D) ab ib tel
    filter_upwards [scalesSmall ha,it] with n hn hi
    have hu : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨by linarith [scalePos n],?_,?_,hi⟩
    · intro s hs
      exact (localDrop px py mx my mf dom loc (scalePos n) hu
        (hn.trans_le (shiftedTime n hs).1)).1
    · intro s hs x
      have hl := hn.trans_le (shiftedTime n hs).1
      rw [localDefect_eq]
      exact ⟨(pointDrop px py mx my mf dom (scalePos n) hl k ρ x).1,
        pairMoment px py mx my mf dom (scalePos n)
          (by linarith [scalePos n] : scale n < s+2*scale n) k x⟩
  · exact lim.congr' (Eventually.of_forall fun n =>
      (orderFactors (P := P) (F := F) (Φ := Φ) (X := X) (Y := Y) a b k ρ n).symm)

variable [F.IsRightContinuous] [F.IsComplete P]
open SHEClosed.Actual.Regularity SHEClosed.Joint

theorem whiteOfLocal {W : WhiteNoise P F} (hm : μ ≠ 0)
    (sx : Gaussian.WeakSolution W γ μ X u) (sy : Gaussian.WeakSolution W γ μ Y v)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (loc : NonnegativeDefect P F Φ X Y (scaling 2 γ) ρ) :
    Decay P F Φ X Y (scaling 2 γ) ρ :=
  decayOfLocal ((gaussian_iff hm).mpr sx).paths ((gaussian_iff hm).mpr sy).paths
    (gaussianMassVariation sx).1 (gaussianMassVariation sy).1 mf dom loc

theorem jumpOfLocal {d : Stable.Index} {N : Stable.MarkedPRM d P F} (hm : μ ≠ 0)
    (sx : Stable.LocalWeakSolution N γ μ X u) (sy : Stable.LocalWeakSolution N γ μ Y v)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (loc : NonnegativeDefect P F Φ X Y (scaling d.val γ) ρ) :
    Decay P F Φ X Y (scaling d.val γ) ρ :=
  decayOfLocal ((stable_iff hm).mpr sx).paths ((stable_iff hm).mpr sy).paths
    (stableMassVariation sx).1 (stableMassVariation sy).1 mf dom loc

end CriticalGeometry.L40
