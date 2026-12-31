import FiniteHeat

/- Quantitative replacement for the original finite evolution, before
any weak limit. The constants are independent of the truncation, the
mark layer, the initial measure and the filtered probability space. -/
open MeasureTheory Set Filter Unified SheTheorem Unified.Absorption ProbabilityTheory
  Unified.Stable SHEClosed.Actual SHEClosed.Actual.Driven
open scoped NNReal ENNReal
namespace CriticalGeometry

variable {s r t k : ℝ}

noncomputable def sidePrice (μ : FiniteMeasure ℝ) (s k x y : ℝ) :=
  (4*2^k)*Real.exp (-(1/2048 * (|x-y|^2/s))) * heatMoment (focus s k x μ) 256

theorem scaledLoss (μ : FiniteMeasure ℝ) (hs : 0 < s) (hr : r ∈ Icc (s/2) s)
    (ht : t ∈ Icc (64*s) (128*s)) (hk : 0 ≤ k) (x y : ℝ) :
    2*(r^(-k)*HeatStart.evolve μ t x - r^(-k)*oddMean μ t x y) ≤ sidePrice μ s k x y := by
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr.1
  have b : r^(-k) ≤ 2^k * s^(-k) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hr.1 (neg_nonpos.mpr hk)).trans_eq ?_
    rw [Real.div_rpow hs.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
  rw [sidePrice,← mul_sub,focus,rawZoomMean μ k x hs (by norm_num),mul_comm s (256:ℝ)]
  have p := mul_le_mul_of_nonneg_left (oddLoss μ hs ht x y) (by positivity : 0 ≤ r^(-k))
  have j := HeatStart.nonneg μ (256*s) x
  refine (mul_le_mul_of_nonneg_left (p.trans (mul_le_mul_of_nonneg_right b (by positivity)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

theorem raisePrices {B : Measure (FiniteMeasure ℝ)} {x y d e u v : ℝ}
    (h : replacements B r k x y d e) (hd : d ≤ u) (he : e ≤ v) :
    replacements B r k x y u v := by
  obtain ⟨Q,prob,left,right,⟨i,a⟩,⟨j,b⟩⟩ := h
  exact ⟨Q,prob,left,right,⟨i,a.trans hd⟩,j,b.trans he⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {n : ℕ}
    (D : MarkedPRM a P F) (L : Limit.Layer a n)
    (p : Scheme) (μ : FiniteMeasure ℝ) {d : ℝ} {T : ℝ≥0}

noncomputable def terminal (d : ℝ) (T : ℝ≥0) (w : Ω) :=
  snapshot p μ d T (recordTape D L T w)

noncomputable def side (d : ℝ) (T : ℝ≥0) (x y : ℝ) :=
  retain D L p (substart μ (near x y)) d T (near x y)

theorem sideBelow (ht : 0 < (T:ℝ)) (hd : 0 < d) (x y : ℝ) :
    ∀ᵐ w ∂P, (side D L p μ d T x y w : Measure ℝ) ≤ terminal D L p μ d T w := by
  filter_upwards [sparse_history D L] with w hw
  exact snapshotOrder p Measure.restrict_le_self hd Measure.restrict_le_self (hw T) ht

variable [F.IsComplete P]

theorem sidesProduct (d : ℝ) (T : ℝ≥0) (x y : ℝ) :
    let U := side D L p μ d T x y
    let V := side D L p μ d T y x
    P.map (fun w => (U w,V w)) = (P.map U).prod (P.map V) := by
  have h := splitIndependent D L T (nearMeas x y) (nearMeas y x) (nearDisjoint x y)
  have i := h.comp (snapshotMeas p (substart μ (near x y)) d T)
    (snapshotMeas p (substart μ (near y x)) d T)
  exact i.map_prod_eq_prod_map_map
    (retainMeas D L p _ d T (nearMeas x y)).aemeasurable
    (retainMeas D L p _ d T (nearMeas y x)).aemeasurable

theorem sideBound (hn : p.n = n) (hc : p.c = mean L)
    (ht : 0 < (T:ℝ)) (hd : 0 < d) (hs : 0 < s) (hr : r ∈ Icc (s/2) s)
    (hp : r*128 + (T+d) ∈ Icc (64*s) (128*s)) (hk : 0 ≤ k) (x y : ℝ) :
    let H := fun w => wideAt r k x (terminal D L p μ d T w)
    let J := fun w => wideAt r k x (side D L p μ d T x y w)
    Integrable H P ∧ Integrable J P ∧
      2*((∫ w, H w ∂P) - ∫ w, J w ∂P) ≤ sidePrice μ s k x y := by
  have pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
  have ha : 0 < r*128 := by positivity
  have h := retainFull D L p μ hn hc ht hd ha x
  have j := retainLower D L p μ hn hc ht hd ha x y
  dsimp only [wideAt,focus,terminal,side]
  simp_rw [fun ν => rawZoomMean ν k x pos (by norm_num : (0:ℝ)<128)]
  refine ⟨h.1.const_mul _,j.1.const_mul _,?_⟩
  rw [integral_const_mul,integral_const_mul,h.2]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left j.2 (by positivity : 0 ≤ r^(-k))) _) (by norm_num : (0:ℝ) ≤ 2)).trans
    (scaledLoss μ hs hr hp hk x y)

theorem finiteReplacements (hn : p.n = n) (hc : p.c = mean L)
    (ht : 0 < (T:ℝ)) (hd : 0 < d) (hs : 0 < s) (hr : r ∈ Icc (s/2) s)
    (hp : r*128 + (T+d) ∈ Icc (64*s) (128*s)) (hk : 0 ≤ k) (x y : ℝ) :
    replacements (P.map (terminal D L p μ d T)) r k x y
      (sidePrice μ s k x y) (sidePrice μ s k y x) := by
  have m : Measurable (terminal D L p μ d T) := (snapshotMeas p μ d T).comp (recordMeas D L T)
  have reg : ∀ᵐ w ∂P, terminal D L p μ d T w ∈ Shift.regularMeasures :=
    (sparse_history D L).mono fun w hw => snapshotRegular p μ hd (hw T) ht
  have l := sideBound D L p μ hn hc ht hd hs hr hp hk x y
  have u := sideBound D L p μ hn hc ht hd hs hr hp hk y x
  have ml : Measurable (side D L p μ d T x y) := retainMeas D L p _ d T (nearMeas x y)
  have mu : Measurable (side D L p μ d T y x) := retainMeas D L p _ d T (nearMeas y x)
  exact raisePrices (regularReplacements m reg ml mu (sidesProduct D L p μ d T x y)
    (sideBelow D L p μ ht hd x y) (sideBelow D L p μ ht hd y x) l.1 u.1) l.2.2 u.2.2


variable {b γ : ℝ} (c : SHEClosed.Conditional.Scheme b) (hn : 0 < n)
    (hg : γ ∈ Icc (0:ℝ) 1)

noncomputable def stageState (T : ℝ≥0) :=
  terminal D L (recipe L c hn hg) μ (1/(n:ℝ)) T

theorem stageStateMeas (T : ℝ≥0) : Measurable (stageState D L μ c hn hg T) :=
  (snapshotMeas _ _ _ _).comp (recordMeas D L T)

omit [F.IsComplete P] in
theorem stageStateEq (ht : 0 < T) :
    ∀ᵐ w ∂P, (stageState D L μ c hn hg T w : Measure ℝ) =
      volume.withDensity (fun x => (stage D L μ c hn hg T w x : ℝ≥0∞)) := by
  filter_upwards [(Limit.boxes D L).1,sparse_history D L] with w hw sp
  let q := recipe L c hn hg
  have hd : 0 < 1/(n:ℝ) := by positivity
  have h := snapshotEq q μ hd (sp T) (NNReal.coe_pos.mpr ht)
  exact h.trans (congrArg (Measure.withDensity (volume : Measure ℝ)) (funext (fun x => by
    rw [← generated_at D L q μ hd hw (sp T) ht le_rfl]
    simp [q,stage])))

theorem stageReplacements (ht : 0 < T) (hs : 0 < s) (hr : r ∈ Icc (s/2) s)
    (hsum : r + (T:ℝ) = s) (hd : 1/(n:ℝ) ≤ 127*T) (hk : 0 ≤ k) (x y : ℝ) :
    replacements (P.map (stageState D L μ c hn hg T)) r k x y
      (sidePrice μ s k x y) (sidePrice μ s k y x) := by
  have hsize : (recipe L c hn hg).n = n := by cases c <;> rfl
  have hpos : 0 < 1/(n:ℝ) := by positivity
  refine finiteReplacements D L _ μ hsize (recipe_mean L c hn hg)
    (NNReal.coe_pos.mpr ht) hpos hs hr ?_ hk x y
  exact ⟨by linarith [hr.1],by linarith⟩

end CriticalGeometry
