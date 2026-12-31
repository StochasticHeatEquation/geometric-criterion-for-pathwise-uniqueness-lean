import QZShape
import Unified.Theory08.State
import Unified.Theory14.WeakBoundaryHitScaling

/-! All inputs and landing events are on actual finite measures.  Atomic
measures are permitted in the normalized shape law. -/
noncomputable section
open MeasureTheory Set SheTheorem CriticalGeometry
open scoped NNReal ENNReal
namespace Unified.QuantZoom
open Local17.Physical (Law powerIndex)
open Theory14 (BoundarySolution boundary_zoom_read)
local notation "FM" => FiniteMeasure ℝ
universe v

def offset (α j k : ℝ) :=
  Real.Gamma (α-1) * Theory07.phiZero ^ (α-1) * shapeC j k ^ (β j / 2) / shapeL
def fraction (α j k z : ℝ) :=
  z ^ d j k / (offset α j k + z ^ d j k)
def omega (α j k z : ℝ) := (1 - fraction α j k z)^6
def primitive (α j k : ℝ) (B : Polynomial ℝ) (z : ℝ) :=
  ∫ w in (0:ℝ)..z, omega α j k w * R j k B (fraction α j k w)
def Z (k h x : ℝ) (ν : FM) := heatMoment (zoomState ν h k x) 1
def shapeLaw (j k h x : ℝ) (ν : FM) :=
  Theory08.normalized (fun y => heatKernel h (x-y))
    (fun y => Real.sqrt (shapeC j k / h) * (y-x)) (ν : Measure ℝ)
def psi (α j k : ℝ) (P : Polys) (h x : ℝ) (ν : FM) :=
  let z := Z k h x ν
  let n := shapeLaw j k h x ν
  z * omega α j k z * coeff j k P (fraction α j k z) (Theory08.C n) (Theory08.G n)

variable {α j k h x z L ρ : ℝ} {P : Polys} {ν μ : FM} {K : Law}

theorem offset_pos (r : Regime α j k) : 0 < offset α j k :=
  div_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr r.alpha))
    (Real.rpow_pos_of_pos Theory07.phiZero_pos _)) (Real.rpow_pos_of_pos r.cpos _))
      (by norm_num [shapeL])

theorem frac_mem (r : Regime α j k) (hz : 0 ≤ z) :
    fraction α j k z ∈ Icc (0:ℝ) 1 := by
  have a := offset_pos r
  have b := Real.rpow_nonneg hz (d j k)
  exact ⟨div_nonneg b (add_nonneg a.le b),
    (div_le_one (add_pos_of_pos_of_nonneg a b)).mpr (le_add_of_nonneg_left a.le)⟩

theorem physical_z (hh : 0 < h) (k x : ℝ) (ν : FM) :
    Z k h x ν = h ^ (-k) * HeatStart.evolve ν h x := by
  rw [Z,rawZoomMean _ _ _ hh zero_lt_one,mul_one]

theorem law_probability (hh : 0 < h) (hz : 0 < Z k h x ν) (j : ℝ) :
    IsProbabilityMeasure (shapeLaw j k h x ν) := by
  rw [physical_z hh] at hz
  exact Theory08.normalized_probability (fun _ => heatKernel_nonneg _ _) (by fun_prop)
    (pos_of_mul_pos_right hz (Real.rpow_nonneg hh.le _))

private theorem in_unit {n : Measure ℝ} [IsProbabilityMeasure n] {f : ℝ → ℝ}
    (b : ∀ t, f t ∈ Icc (0:ℝ) 1) : (∫ t, f t ∂n) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun t => (b t).1,?_⟩
  have q := integral_mono_of_nonneg (μ := n) (f := f)
    (ae_of_all _ fun t => (b t).1) (integrable_const (1:ℝ)) (ae_of_all _ fun t => (b t).2)
  simpa using q

theorem physical_shape_bounds (n : Measure ℝ) [IsProbabilityMeasure n] :
    Theory08.C n ∈ Icc (0:ℝ) 1 ∧ Theory08.G n ∈ Icc (0:ℝ) 1 := by
  constructor
  · unfold Theory08.C
    apply in_unit
    intro t
    unfold Theory08.f
    apply in_unit
    intro y
    exact ⟨(Real.exp_pos _).le,(le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using Theory08.K_bound t y)⟩
  · unfold Theory08.G
    apply in_unit
    intro t
    unfold Theory08.g
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))⟩

theorem psi_zero (hz : Z k h x ν = 0) (α j : ℝ) (P : Polys) :
    psi α j k P h x ν = 0 := by simp [psi,hz]

theorem psi_floor (r : Regime α j k) (sg : signs j k P) :
    ∃ m : ℝ, 0 < m ∧ ∀ h : ℝ, 0 < h → ∀ x : ℝ, ∀ ν : FM,
      m * (Z k h x ν * omega α j k (Z k h x ν)) ≤ psi α j k P h x ν := by
  obtain ⟨m,hm,b⟩ := coeff_lower r sg
  refine ⟨m,hm,?_⟩
  intro h hh x ν
  have zn : 0 ≤ Z k h x ν := heatMomentNonneg _ _
  rcases zn.eq_or_lt with e|e
  · rw [psi_zero e.symm,← e,zero_mul,mul_zero]
  let := law_probability hh e j
  obtain ⟨hc,hg⟩ := physical_shape_bounds (shapeLaw j k h x ν)
  rw [mul_comm m]
  exact mul_le_mul_of_nonneg_left (b _ (frac_mem r zn) _ hc _ hg)
    (mul_nonneg zn (by unfold omega; positivity))

def boxRead (L : ℝ) : FM → ℝ :=
  {ν : FM | hitBox L ν}.indicator (fun _ => 1)

theorem box_meas (L : ℝ) : MeasurableSet {ν : FM | hitBox L ν} :=
  (measurableSet_le measurable_const (heatMomentMeas zero_lt_one)).inter
    (measurableSet_le (heatMomentMeas (by norm_num : (0:ℝ) < 128)) measurable_const)

theorem box_z (hL : 0 < L) (hν : hitBox L ν) :
    heatMoment ν 1 ∈ Icc L⁻¹ (Real.sqrt 128 * L) := by
  have nz : ν ≠ 0 := by
    intro he
    have hz : 0 < heatMoment ν 1 := (inv_pos.mpr hL).trans_le hν.1
    rw [he] at hz
    exact hz.ne' (Local17.Physical.moment_zero 1)
  exact ⟨hν.1,(Local17.Physical.narrow_le ⟨ν,nz⟩).trans
    (mul_le_mul_of_nonneg_left hν.2 (Real.sqrt_nonneg _))⟩

theorem psi_box (r : Regime α j k) (sg : signs j k P) (hL : 0 < L) :
    ∃ a : ℝ, 0 < a ∧ ∀ h : ℝ, 0 < h → ∀ x : ℝ, ∀ ν : FM,
      a * boxRead L (zoomState ν h k x) ≤ psi α j k P h x ν := by
  obtain ⟨m,hm,low⟩ := psi_floor r sg
  let U := Real.sqrt 128 * L
  let b := offset α j k
  have bp : 0 < b := offset_pos r
  have u : 0 < U := by unfold U; positivity
  let t := b / (b + U ^ d j k)
  have tp : 0 < t := by unfold t; positivity
  refine ⟨m * (L⁻¹ * t^6),by positivity,?_⟩
  intro h hh x ν
  have zn : 0 ≤ Z k h x ν := heatMomentNonneg _ _
  refine le_trans ?_ (low h hh x ν)
  by_cases hb : hitBox L (zoomState ν h k x)
  · rw [boxRead,Set.indicator_of_mem (show zoomState ν h k x ∈ {η : FM | hitBox L η} from hb),
      mul_one]
    have mem : Z k h x ν ∈ Icc L⁻¹ U := box_z hL hb
    have e : 1 - fraction α j k (Z k h x ν) = b / (b + Z k h x ν ^ d j k) := by
      change 1 - Z k h x ν ^ d j k / (b + Z k h x ν ^ d j k) = _
      field_simp
      ring
    have l : t ≤ 1 - fraction α j k (Z k h x ν) := by
      rw [e]
      exact div_le_div_of_nonneg_left bp.le (by positivity)
        (add_le_add_right (Real.rpow_le_rpow zn mem.2 r.dpos.le) _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul mem.1 (pow_le_pow_left₀ tp.le l 6)
      (by positivity) zn) hm.le
  rw [boxRead,Set.indicator_of_notMem
    (show zoomState ν h k x ∉ {η : FM | hitBox L η} from hb),mul_zero]
  exact mul_nonneg hm.le (mul_nonneg zn (by unfold omega; positivity))

def region : Set (ℝ × ℝ) := Icc (1:ℝ) 3 ×ˢ Icc (-1:ℝ) 1
def extended : Set (ℝ × ℝ) := Icc (1:ℝ) 5 ×ˢ Icc (-1:ℝ) 1

theorem region_compact : IsCompact region := isCompact_Icc.prod isCompact_Icc
theorem region_meas : MeasurableSet region := region_compact.measurableSet

private theorem start_cont (μ : FM) (k : ℝ) {D : ℝ} (hd : 0 < D) :
    ContinuousOn (fun p : ℝ × ℝ => heatMoment (zoomState μ p.1 k p.2) D) extended := by
  let f := fun p : ℝ × ℝ => p.1 ^ (-k) * HeatStart.evolve μ (p.1 * D) p.2
  have cf : ContinuousOn f extended := by
    intro p hp
    have ht : 0 < p.1 := zero_lt_one.trans_le hp.1.1
    have m : ContinuousAt (fun q : ℝ × ℝ => (q.1 * D,q.2)) p := by fun_prop
    exact ((continuousAt_fst.rpow_const (Or.inl ht.ne')).mul
      ((HeatStart.joint_continuous μ (mul_pos ht hd) p.2).comp (f := fun q : ℝ × ℝ => (q.1 * D,q.2)) m)).continuousWithinAt
  exact cf.congr fun p hp => rawZoomMean _ _ _ (zero_lt_one.trans_le hp.1.1) hd

theorem initial_box (hμ : μ ≠ 0) (k : ℝ) :
    ∃ A : ℝ, 0 < A ∧ (∃ η : FM, hitBox A η) ∧
      ∀ p ∈ extended, hitBox A (zoomState μ p.1 k p.2) := by
  have comp : IsCompact extended := isCompact_Icc.prod isCompact_Icc
  have mem : ((1,0) : ℝ × ℝ) ∈ extended := by norm_num [extended]
  obtain ⟨p,hp,lo⟩ := comp.exists_isMinOn ⟨_,mem⟩ (start_cont μ k zero_lt_one)
  obtain ⟨q,_,hi⟩ := comp.exists_isMaxOn ⟨_,mem⟩ (start_cont μ k (by norm_num : (0:ℝ)<128))
  let z := Z k p.1 p.2 μ
  have ht : 0 < p.1 := zero_lt_one.trans_le hp.1.1
  have zp : 0 < z := by
    unfold z
    rw [physical_z ht]
    apply mul_pos (Real.rpow_pos_of_pos ht _)
    rw [HeatStart.evolve,integral_pos_iff_support_of_nonneg (fun _ => heatKernel_nonneg _ _)
      (HeatStart.slice_integrable μ ht _),show Function.support
        (fun y : ℝ => heatKernel p.1 (p.2 - y)) = univ by
          ext y; simp [(heatKernel_pos ht _).ne']]
    exact pos_of_ne_zero (Measure.measure_univ_ne_zero.mpr fun e => hμ (Subtype.ext e))
  let A := max z⁻¹ (heatMoment (zoomState μ q.1 k q.2) 128)
  have le : z⁻¹ ≤ A := le_max_left _ _
  have pos := (inv_pos.mpr zp).trans_le le
  have all : ∀ r ∈ extended, hitBox A (zoomState μ r.1 k r.2) := by
    intro r hr
    exact ⟨((inv_anti₀ (inv_pos.mpr zp) le).trans_eq (inv_inv z)).trans (lo hr),
      (hi hr).trans (le_max_right _ _)⟩
  exact ⟨A,pos,⟨_,all _ mem⟩,all⟩

/-- Required output of box-return-proof on the unmodified physical kernel. -/
def BoxReturn (K : Law) (k ρ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → (∃ μ : FM, hitBox A μ) →
    ∃ L : ℝ, 0 < L ∧ ∃ c : ℝ, 0 < c ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ : FM, hitBox A μ →
        c * s^ρ ≤ unitQ K k s (boxRead L) μ

variable {Ω : Type v} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete Q]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}

def expected (Q : Measure Ω) (X : Paths.Process Ω) (α j k : ℝ) (P : Polys)
    (h : ℝ) (p : ℝ × ℝ) :=
  ∫ w, psi α j k P h p.2 (X p.1.toNNReal w) ∂Q

theorem physical_lower (hμ : μ ≠ 0) (sol : BoundarySolution Q F K α γ μ X u)
    (hr : 0 < ρ) (br : BoxReturn K (powerIndex α γ) ρ)
    (r : Regime α j (powerIndex α γ)) (sg : signs j (powerIndex α γ) P)
    (it : ∀ h ∈ Ioo (0:ℝ) 2, ∀ p ∈ region,
      Integrable (fun w => psi α j (powerIndex α γ) P h p.2 (X p.1.toNNReal w)) Q) :
    ∃ b : ℝ, 0 < b ∧ ∀ h ∈ Ioo (0:ℝ) 2, ∀ p ∈ region,
      b * h^ρ ≤ expected Q X α j (powerIndex α γ) P h p := by
  let k := powerIndex α γ
  obtain ⟨A,hA,ne,initial⟩ := initial_box hμ k
  obtain ⟨L,hL,c,hc,ret⟩ := br A hA ne
  obtain ⟨a,ha,mn⟩ := psi_box r sg hL
  refine ⟨a * c / (5:ℝ)^ρ,by positivity,?_⟩
  intro h hh p hp
  have pos := hh.1
  let T := p.1 + h
  have ht : (T,p.2) ∈ extended := by
    refine ⟨⟨?_,?_⟩,hp.2⟩ <;> dsimp [T] <;> linarith [hp.1.1,hp.1.2,hh.2]
  have le : h ≤ T := by unfold T; linarith [hp.1.1]
  have tp := pos.trans_le le
  obtain ⟨hx,z,_⟩ := sol.data hμ tp
  have idT : T-h = p.1 := add_sub_cancel_right _ _
  let Y := fun w => zoomState (X p.1.toNNReal w) h k p.2
  have my : Measurable Y := (focusMeas _ _ _).comp (hx.1.adapted.measurable (i := p.1.toNNReal))
  have mi : Integrable (fun w => boxRead L (Y w)) Q :=
    (integrable_const (1:ℝ)).indicator (my (box_meas L))
  have mB : Measurable (boxRead L) := measurable_const.indicator (box_meas L)
  have law : (∫ w, boxRead L (Y w) ∂Q) = unitQ K k (h/T) (boxRead L) (focus T k p.2 μ) := by
    rw [← boundary_zoom_read hx z mB pos le p.2]
    unfold atZoom
    rw [idT]
  have prob := ret (h/T) ⟨div_pos pos tp,(div_le_one tp).mpr le⟩ _ (initial _ ht)
  have rate := Real.rpow_le_rpow (div_nonneg pos.le (show (0:ℝ) ≤ 5 by norm_num))
    (div_le_div_of_nonneg_left pos.le tp ht.1.2) hr.le
  calc
    _ = a * (c * (h / 5)^ρ) := by rw [Real.div_rpow pos.le (by norm_num)]; ring
    _ ≤ a * (∫ w, boxRead L (Y w) ∂Q) := by
      rw [law]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left rate hc.le).trans prob) ha.le
    _ ≤ _ := by
      rw [← integral_const_mul]
      exact integral_mono (mi.const_mul a) (it h hh p hp) (fun w => mn h pos p.2 _)

end Unified.QuantZoom
