import SHEUnified.K5.NormalizedResolventBounds
import SHEUnified.R5B.WeightedVagueCompactness
import Unified.Local17.CompactTests
import Unified.Local17.PhysicalKernel
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Order.IsLUB
import Unified.Local17.SmallTarget
import Unified.Local17.PhysicalRadius
import Unified.Local17.PositiveBoxes
import Unified.Local17.SurvivalSmoothing

/-! Based on candidate 08.1 for positive-discrete-zoom-eigenfunction-proof.
    Kernel on the nonzero states. Includes zero in the metric hypotheses. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Local17 Unified.Local17.Physical
open scoped Topology ENNReal ContDiff
namespace SHEUnified.EigenBridge

open SHEUnified.K5.Resolvent
open SHEUnified.R5B
variable {P : Kernel State State} {q r θ M C η : ℝ}

def LevelSmoothing (P : Kernel State State) (θ : ℝ) (d : Metrics) : Prop :=
  ∀ (u : ℕ → State → ℝ) (A : ℝ), (∀ n, Measurable (u n)) →
    (∀ n, CombinedBound V (modulus Y cost θ) (u n) A) →
    Equi d (fun n => restoreZero 0 (act P (u n)))

/-- The output level is chosen before the finite test list. The infimum
    over the starting box is taken after the test list and tolerance. -/
def HitsBy (P : Kernel State State) (ok : (ℝ → ℝ) → Prop) : Prop :=
  ∀ L : ℝ, 0 < L → (box Y Z L).Nonempty → ∀ π : State, ∃ R : ℝ, Y π ≤ R ∧
    ∀ (m : ℕ) (g : Fin m → ℝ → ℝ), (∀ i, ok (g i)) →
      (∀ i, HasCompactSupport (g i)) → ∀ δ : ℝ, 0 < δ →
      ∃ p : ℝ, 0 < p ∧ ∀ x ∈ box Y Z L, ENNReal.ofReal p ≤
        P x {y | Y y ≤ R ∧ ∀ i, |test (g i) y - test (g i) π| < δ}

abbrev FixedLevelAccess (P : Kernel State State) := HitsBy P (fun g => ContDiff ℝ ∞ g)

def MainDrift (P : Kernel State State) (q M C : ℝ) :=
  ∀ x, positiveAct P V x ≤ ENNReal.ofReal
    (q * V x + C * (box Y Z M).indicator (fun _ => (1 : ℝ)) x)

def Floors (F : State → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ a : ℝ, 0 < a ∧ ∀ x ∈ box Y Z L, a ≤ F x

def smoothRead (L : ℝ) (g : SmoothTest) (x : S L) : ℝ :=
  ∫ z, g.val z ∂x.val

theorem smoothRead_cont {L : ℝ} [MetricSpace (S L)] (v : IsVague L)
    (g : SmoothTest) : Continuous (smoothRead L g) := by
  let G : Unified.Theory06.Vague.Test :=
    ⟨⟨g.val,g.property.1.continuous⟩,g.property.2⟩
  exact (continuous_apply G).comp (vague_topology v).continuous

/-- Error measured using the heat weight works for locally finite measures,
    without a common total mass bound. -/
theorem smoothRead_sep (L : ℝ) (hL : 0 < L) (x y : S L)
    (eq : ∀ g, smoothRead L g x = smoothRead L g y) : x = y := by
  apply (point_bijective L).1
  apply Subtype.ext
  funext i
  let f := i.val
  change (∫ z, f z ∂x.val) = (∫ z, f z ∂y.val)
  by_contra ne
  let a := ∫ z, f z ∂x.val
  let b := ∫ z, f z ∂y.val
  let δ := |a - b| / (3 * L)
  have hp : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have dp : 0 < δ := div_pos hp (by positivity)
  have ht : (0 : ℝ) < 128 := by norm_num
  obtain ⟨g,c,u,s⟩ := f.continuous.exists_contDiff_approx ⊤
    (ε := fun z => δ * heatKernel 128 z)
    (continuous_const.mul (continuous_heatKernel ht))
    (fun z => mul_pos dp (heatKernel_pos ht z))
  let G : SmoothTest := ⟨g,c,f.hasCompactSupport.mono s⟩
  have err (w : S L) :
      |smoothRead L G w - (∫ z, f z ∂w.val)| ≤ δ * L := by
    let := w.property.1
    change |(∫ z, g z ∂w.val) - (∫ z, f z ∂w.val)| ≤ δ * L
    have gi : Integrable g w.val :=
      c.continuous.integrable_of_hasCompactSupport (f.hasCompactSupport.mono s)
    rw [← integral_sub gi f.integrable, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (w.property.2.1.const_mul δ)
      (ae_of_all _ fun z => ?_)).trans ?_
    · have zerr := (u z).le
      rw [dist_eq_norm] at zerr
      exact zerr
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left w.property.2.2 dp.le
  have hx : |smoothRead L G y - a| ≤ δ * L := by rw [← eq G]; exact err x
  have hy : |smoothRead L G y - b| ≤ δ * L := err y
  have hδ : δ * (3 * L) = |a-b| := div_mul_cancel₀ _ (by positivity : 3*L ≠ 0)
  have h := abs_sub_le a (smoothRead L G y) b
  rw [abs_sub_comm a (smoothRead L G y)] at h
  linarith only [h,hx,hy,hδ,hp]

/-- Convert metric equicontinuity to the existing finite-test interface. -/
theorem tests {d : Metrics} (v : VagueMetrics d) (smooth : LevelSmoothing P θ d) :
    testSmoothing P θ := by
  intro f A mf bd L hL ε he
  let := d L hL
  let := (vague_uniform_metric_transfer (v L hL)).1
  obtain ⟨η,hη,close⟩ := smooth f A mf bd L hL ε he
  obtain ⟨m,g,δ,hδ,small⟩ := compact_tests (smoothRead L)
    (smoothRead_cont (v L hL)) (smoothRead_sep L hL) hη
  refine ⟨m,fun i => (g i).val,δ,hδ,fun i => (g i).property.1,
    fun i => (g i).property.2,fun x hx y hy h n => ?_⟩
  let a : Unified.Theory06.Vague.Part L := ⟨x.val,hx⟩
  let b : Unified.Theory06.Vague.Part L := ⟨y.val,hy⟩
  have k := close a b (small (finite L a) (finite L b) h) n
  change dist (restoreZero 0 (act P (f n)) x.val) (restoreZero 0 (act P (f n)) y.val) < ε at k
  rw [restoreZero_val,restoreZero_val,Real.dist_eq] at k
  exact k.le

theorem extension {d : Metrics} (v : VagueMetrics d) (smooth : LevelSmoothing P θ d)
    {F : State → ℝ} (mf : Measurable F) {A : ℝ}
    (bd : CombinedBound V (modulus Y cost θ) F A)
    (hr : 0 < r) (eig : ∀ x, act P F x = r * F x) :
    ∃ l, ExtendsOn d (restoreZero 0 F) l := by
  let u := fun _ : ℕ => restoreZero 0 (act P F)
  have eq : Equi d u := smooth (fun _ => F) A (fun _ => mf) (fun _ => bd)
  choose G agree cont using fun L =>
    Unified.Theory06.Vague.extend_dense (Unified.Theory06.Vague.embed_dense L)
      (all_moduli v eq L)
  let g := fun L x => G L 0 x / r
  refine ⟨_,pull_extension v (g := g) ?_⟩
  intro L
  refine ⟨((cont L).continuous 0).div_const r,fun a => ?_⟩
  change G L 0 (Unified.Theory06.Vague.embed L a) / r = restoreZero 0 F a.val
  rw [agree L 0 a]
  change restoreZero 0 (act P F) a.val / r = restoreZero 0 F a.val
  by_cases h : a.val = 0
  · simp [h]
  let x : State := ⟨a.val,h⟩
  change restoreZero 0 (act P F) x.val / r = restoreZero 0 F x.val
  rw [restoreZero_val,restoreZero_val,eig,mul_div_cancel_left₀ _ hr.ne']

theorem floors_by {ok : (ℝ → ℝ) → Prop} (sub : ∀ x, P x univ ≤ 1) (access : HitsBy P ok)
    (hr : 0 < r)
    {F : State → ℝ} (mf : Measurable F) (unit : HasWeightedNorm V F 1)
    (vague : ∀ L : ℝ, 0 < L → ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (g : Fin m → ℝ → ℝ) (δ : ℝ), 0 < δ ∧
        (∀ i, ok (g i)) ∧ (∀ i, HasCompactSupport (g i)) ∧
        ∀ μ, Y μ ≤ L → ∀ ν, Y ν ≤ L →
          (∀ i, |test (g i) μ - test (g i) ν| < δ) →
          |act P F μ - act P F ν| ≤ ε)
    (eig : ∀ x, 0 ≤ F x ∧ F x ≤ V x ∧ Integrable F (P x) ∧ act P F x = r * F x) :
    Floors F := by
  intro L hL
  by_cases ne : (box Y Z L).Nonempty
  case neg => exact ⟨1,one_pos,fun x hx => (ne ⟨x,hx⟩).elim⟩
  have high : ∃ x, 0 < F x := by
    by_contra! h
    apply (one_pos : (0:ℝ) < 1).not_ge
    apply unit.2
    rintro _ ⟨x,rfl⟩
    simp [le_antisymm (h x) (eig x).1]
  obtain ⟨π,hπ⟩ := high
  obtain ⟨R,hR,hit⟩ := access L hL ne π
  obtain ⟨m,g,δ,hδ,cg,sg,close⟩ :=
    vague R ((yp π).trans_le hR)
      (r * (F π / 2)) (by positivity)
  obtain ⟨p,hp,hits⟩ := hit m g cg sg δ hδ
  let a := F π / 2
  have ha : 0 < a := half_pos hπ
  let B := {x | a ≤ F x}
  have mb : MeasurableSet B := measurableSet_le measurable_const mf
  refine ⟨a * p / r, by positivity,fun x hx => ?_⟩
  have hmass : ENNReal.ofReal p ≤ P x B := by
    refine (hits x hx).trans (measure_mono ?_)
    rintro y ⟨hy,t⟩
    have e := close y hy π hR t
    rw [(eig y).2.2.2,(eig π).2.2.2] at e
    change F π / 2 ≤ F y
    apply le_of_mul_le_mul_left _ hr
    linarith [(abs_le.mp e).1]
  let : IsFiniteMeasure (P x) := ⟨(sub x).trans_lt ENNReal.one_lt_top⟩
  have mp : p ≤ (P x).real B := by
    have u := ENNReal.toReal_mono (measure_ne_top (P x) B) hmass
    rwa [ENNReal.toReal_ofReal hp.le] at u
  have i := (eig x).2.2.1
  have lower : a * (P x).real B ≤ ∫ y in B, F y ∂P x :=
    setIntegral_ge_of_const_le_real mb (measure_ne_top _ _) (fun _ h => h) i.integrableOn
  rw [div_le_iff₀' hr,← (eig x).2.2.2]
  exact (mul_le_mul_of_nonneg_left mp ha.le).trans (lower.trans
    (setIntegral_le_integral i (ae_of_all _ fun y => (eig y).1)))

theorem floors (sub : ∀ x, P x univ ≤ 1) (access : FixedLevelAccess P)
    (vague : testSmoothing P θ) (hr : 0 < r)
    {F : State → ℝ} (mf : Measurable F) (unit : HasWeightedNorm V F 1)
    {A : ℝ} (bd : CombinedBound V (modulus Y cost θ) F A)
    (eig : ∀ x, 0 ≤ F x ∧ F x ≤ V x ∧ Integrable F (P x) ∧ act P F x = r * F x) :
    Floors F := by
  refine floors_by sub access hr mf unit ?_ eig
  intro L hL ε hε
  obtain ⟨m,g,δ,hδ,c,s,t⟩ :=
    vague (fun _ => F) A (fun _ => mf) (fun _ => bd) L hL ε hε
  exact ⟨m,g,δ,hδ,c,s,fun μ a ν b h => t μ a ν b h 0⟩

/-- Includes n = 0 and q = 0. The coefficient before relaxing it to B*r^n
    is exactly B*(r^n - q^n). -/
theorem powers (hq : 0 ≤ q) (hr : q < r) (hm : 0 < M) (hc : 0 < C)
    (hd : MainDrift P q M C) {F : State → ℝ} (pos : Floors F)
    (eig : ∀ x, 0 ≤ F x ∧ F x ≤ V x ∧ Integrable F (P x) ∧ act P F x = r * F x) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∀ x,
      Integrable ((act P)^[n] V) (P x) ∧
      (act P)^[n] V x ≤ q ^ n * V x + B * r ^ n * F x := by
  obtain ⟨a,ha,low⟩ := pos M hm
  let A := C / a
  let B := A / (r-q)
  have b : 0 < B := div_pos (div_pos hc ha) (sub_pos.mpr hr)
  have rel : B * (r-q) = A := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
  have mv : Measurable V := measurable_weight my mz (1/4) 8
  have pv (x) : Integrable V (P x) ∧ act P V x ≤ q * V x + A * F x := by
    obtain ⟨i,h⟩ := from_positive mv (fun y => (v_pos y).le)
      (add_nonneg (mul_nonneg hq (v_pos x).le)
        (mul_nonneg hc.le (indicator_nonneg (fun _ _ => zero_le_one) _))) (hd x)
    refine ⟨i,h.trans (add_le_add le_rfl ?_)⟩
    by_cases hx : x ∈ box Y Z M
    · rw [indicator_of_mem hx,mul_one]
      exact (div_mul_cancel₀ C ha.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (low x hx) (div_pos hc ha).le)
    rw [indicator_of_notMem hx,mul_zero]
    exact mul_nonneg (div_pos hc ha).le (eig x).1
  let D := fun n : ℕ => B * (r ^ n - q ^ n)
  have step (n : ℕ) : q ^ n * A + D n * r = D (n+1) := by
    unfold D
    rw [← rel, pow_succ, pow_succ]
    ring
  have bound (n : ℕ) : ∀ x, (act P)^[n] V x ≤ q ^ n * V x + D n * F x := by
    induction n with
    | zero => intro x; simp [D]
    | succ n ih =>
      intro x
      let g := fun y => q^n * V y + D n * F y
      have ig : Integrable g (P x) :=
        ((pv x).1.const_mul _).add ((eig x).2.2.1.const_mul _)
      have it : Integrable ((act P)^[n] V) (P x) :=
        ig.mono_nonneg (measurable_iterate mv n).aestronglyMeasurable
          (ae_of_all _ (iterate_nonneg (fun y => (v_pos y).le) n)) (ae_of_all _ ih)
      rw [Function.iterate_succ_apply']
      refine (integral_mono it ig ih).trans ?_
      unfold g
      rw [integral_add ((pv x).1.const_mul _) ((eig x).2.2.1.const_mul _),
        integral_const_mul,integral_const_mul]
      change q ^ n * act P V x + D n * act P F x ≤ _
      rw [(eig x).2.2.2,← step, pow_succ]
      exact (add_le_add (mul_le_mul_of_nonneg_left (pv x).2 (pow_nonneg hq n))
        (le_refl (D n * (r * F x)))).trans_eq (by ring)
  refine ⟨B,b,fun n x => ⟨?_,(bound n x).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_self _ (pow_nonneg hq n)) b.le) (eig x).1))⟩⟩
  exact (((pv x).1.const_mul (q^n)).add ((eig x).2.2.1.const_mul (D n))).mono_nonneg
    (measurable_iterate mv n).aestronglyMeasurable
    (ae_of_all _ (iterate_nonneg (fun y => (v_pos y).le) n)) (ae_of_all _ (bound n))

theorem normalize_sequence {d : ℝ → ℝ} (divg : Tendsto d (𝓝[>] r) atTop) :
    ∃ t : ℕ → ℝ, (∀ n, r < t n) ∧ (∀ n, 1 ≤ d (t n)) ∧
      Tendsto t atTop (𝓝 r) ∧ Tendsto (fun n => d (t n)) atTop atTop := by
  obtain ⟨l,_,hl,tl⟩ := exists_seq_strictAnti_tendsto_nhdsWithin r
  have td := divg.comp tl
  obtain ⟨N,hN⟩ := eventually_atTop.1 (td.eventually (eventually_ge_atTop 1))
  have sh : Tendsto (fun n : ℕ => n + N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id
  let t := fun n : ℕ => l (n+N)
  exact ⟨t,fun n => hl _,fun n => hN _ (Nat.le_add_left N n),
    (tl.mono_right nhdsWithin_le_nhds).comp sh,td.comp sh⟩

/-- Work directly with an arbitrary kernel on the punctured space.
    Divergence is the right-hand norm divergence of the manuscript. -/
theorem positive_discrete_zoom_eigenfunction (P : Kernel State State)
    (sub : ∀ x, P x univ ≤ 1) (hq : 0 ≤ q) (hr : q < r) (hm : 0 < M) (hc : 0 < C)
    (he : η ∈ Ioo (0:ℝ) 1) (ht : θ ∈ Ioo (0:ℝ) 1)
    (cv : Converges P r)
    (divg : Tendsto (fullNorm P) (𝓝[>] r) atTop)
    (main : MainDrift P q M C) (aux : Drift P q M C) (mix : Mixed P C η)
    (reg : Regularity P θ) {d : Metrics} (v : VagueMetrics d)
    (smooth : LevelSmoothing P θ d) (access : FixedLevelAccess P) :
    ∃ F : State → ℝ, Measurable F ∧ HasWeightedNorm V F 1 ∧
      (∃ S : ℝ, 0 ≤ S ∧ semi θ F ≤ ENNReal.ofReal S) ∧
      (∀ x, 0 ≤ F x ∧ F x ≤ V x ∧ Integrable F (P x) ∧ act P F x = r * F x) ∧
      Floors F ∧ (∃ g, ExtendsOn d (restoreZero 0 F) g) ∧
      RelativeDecay Y Z (fun _ : Unit => F) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∀ x, Integrable ((act P)^[n] V) (P x) ∧
        (act P)^[n] V x ≤ q ^ n * V x + B * r ^ n * F x := by
  obtain ⟨t,hl,hN,tr,td'⟩ := normalize_sequence divg
  let D := fun n => fullNorm P (t n)
  let H := fun n => SHEUnified.K5.Resolvent.resolvent P (t n)
  let f := fun n => normalize (D n) (H n)
  have seq (n : ℕ) : admissibleSum P Y Z r (t n) (D n) (H n) :=
    ⟨hl n,hN n,
      has_norm (finite_norm sub hq hr hm hc aux cv (hl n)),convergence cv (hl n)⟩
  have iy (x) := (mixed_input hc mix x).1
  have iv : ∀ x, Integrable V (P x) :=
    integrable_weight my mz yp zn sub iy (p := 1/4) (by constructor <;> norm_num) 8
  have off : ∀ u ∈ ({1/8,3/8} : Set ℝ), ∀ x ∉ box Y Z M,
      act P (auxWeight Y Z u) x ≤ q * auxWeight Y Z u x := by
    intro u hu x hx
    simpa only [indicator_of_notMem hx,mul_zero,add_zero] using
      (drift_input hq hc aux hu x).2
  obtain ⟨⟨S,s0,osc⟩,tail⟩ := Unified.Local17.normalized_resolvent_bounds
    (l := t) (D := D) (h := H) my mz yp zp narrow_le ht cost_nonneg cost_controls
    sub hq hr hm (smoothing sub iy reg) off hc he iy (fun x => (mixed_input hc mix x).2) seq
  have rp := hq.trans_lt hr
  have dp (n) := zero_lt_one.trans_le (seq n).2.1
  have lp (n) := rp.trans (seq n).1
  have mj : Measurable J := measurable_probe mz
  have ij := probe_iterable mz zn sub
  have pt (n) := (seq n).2.2.2.pointwise v_pos
  have mf (n) : Measurable (f n) :=
    (measurable_of_tendsto_metrizable (fun i => measurable_sums mj i)
      (tendsto_pi_nhds.mpr (pt n))).div_const _
  have bd (n x) : |f n x| ≤ V x := by
    have b := ((seq n).2.2.1.normalize_one (dp n)).bound v_pos x
    rw [one_mul] at b
    exact b
  have nn (n x) : 0 ≤ f n x := by
    obtain ⟨lo,le,_⟩ := normalized_bounds v_pos j_nonneg (lp n) (dp n) (seq n).2.2.1 (pt n) 0 x
    exact lo.trans le
  have recn (n x) : f n x = J x / D n + (t n)⁻¹ * act P (f n) x :=
    normalized_recursion mj j_nonneg v_pos iv ij (lp n) (dp n) (seq n).2.2.1 (pt n) x
  have vague := tests v smooth
  have cov := resolvent_cover (l := t) (D := D) vague mf (fun i => (osc i).2)
    rp (fun i => (seq i).1) (fun i => (seq i).2.1) recn
  have ta : RelativeDecay Y Z (fun n x => |f n x|) := by
    simp_rw [abs_of_nonneg (nn _ _)]
    exact tail
  obtain ⟨φ,F,hφ,w⟩ := finite_extraction bd cov ta
  have pl := w.pointwise v_pos
  obtain ⟨meas,one,eig⟩ := extracted_resolvent_eigen (l := t ∘ φ)
    (D := D ∘ φ) (h := H ∘ φ) v_pos iv mj j_nonneg ij rp
    (fun i => (seq (φ i)).1) (fun i => (seq (φ i)).2.1)
    (tr.comp hφ.tendsto_atTop) (td'.comp hφ.tendsto_atTop)
    (fun i => (seq (φ i)).2.2.1) (fun i => (seq (φ i)).2.2.2) w
  have oscF := osc_limit pl (fun i => (osc (φ i)).1)
  have cmb : CombinedBound V (modulus Y cost θ) F (1+S) :=
    ⟨1,S,zero_le_one,s0,le_rfl,one.bound v_pos,oscF⟩
  have pos := floors sub access vague rp meas one cmb eig
  have decay : RelativeDecay Y Z (f ∘ φ) := by
    intro ε hp
    filter_upwards [tail ε hp] with L hL i
    exact hL (φ i)
  exact ⟨F,meas,one,⟨S,s0,(semi_iff s0).mpr oscF⟩,eig,pos,
    extension v smooth meas cmb rp (fun x => (eig x).2.2.2),decay_limit decay pl,
    powers hq hr hm hc main pos eig⟩

end SHEUnified.EigenBridge
end

/-! Readings on the actual locally finite levels. The estimates at zero
use a common small nonzero state for every member of the family. -/

noncomputable section
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory (Kernel)
open Unified.Local17 Unified.Local17.Physical
open Unified.Theory06
open Unified.Theory06.Vague (Part Test embed Chart)
open SHEUnified.R5B
open scoped Topology ENNReal ContDiff
namespace SHEUnified.EigenBridge
variable {P : Kernel State State} {θ q r M C L : ℝ}


abbrev charts : Metrics := fun L _ => levelMetric L

theorem charts_vague : VagueMetrics charts := fun L _ => vague_level_metric_equiv L

def obs (g : ℝ → ℝ) (a : FM) := ∫ z, g z ∂(a : Measure ℝ)

/-- Uniform on the *whole* finite sublevel, including zero. -/
theorem compact_read [MetricSpace (S L)] (v : IsVague L)
    (g : Test) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : Part L, dist (finite L a) (finite L b) < δ →
      |obs g a.val - obs g b.val| < ε := by
  let := (vague_uniform_metric_transfer v).1
  have e : Continuous (fun x : S L => readTests L x g) :=
    (continuous_apply g).comp (vague_topology v).continuous
  obtain ⟨δ,hδ,m⟩ := (Metric.uniformContinuous_iff.mp (metric_heine_cantor e)) ε he
  refine ⟨δ,hδ,fun a b h => ?_⟩
  rw [← Real.dist_eq]
  exact m (a := finite L a) (b := finite L b) h

/-- In particular, no common bound on total mass is needed. -/
theorem narrow_exterior {δ : ℝ} (hd : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, x ∉ Icc (-R) R →
      heatKernel 1 x ≤ δ * heatKernel 128 x := by
  let A := (Real.sqrt (2*Real.pi*1))⁻¹
  let B := (Real.sqrt (2*Real.pi*128))⁻¹
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  let R := 1 + 256*(A/(δ*B))
  have r : 1 ≤ R := by unfold R; exact le_add_of_nonneg_right (by positivity)
  refine ⟨R,zero_lt_one.trans_le r,fun x hx => ?_⟩
  have xx : R ≤ x^2 := by
    have a : R < |x| := lt_of_not_ge fun q => hx (abs_le.mp q)
    nlinarith [sq_abs x]
  have q : A/(δ*B) ≤ Real.exp (127*x^2/256) := by
    unfold R at xx
    linarith [Real.add_one_le_exp (127*x^2/256),sq_nonneg x]
  have w : A * Real.exp (-(127*x^2/256)) ≤ δ*B := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm (δ*B)]
    exact (div_le_iff₀ (by positivity)).mp q
  rw [heatKernel,ite_eq_left zero_lt_one,heatKernel,
    ite_eq_left (by norm_num : (0:ℝ)<128),
    show -x^2/(2*1) = -(127*x^2/256)+ -x^2/(2*128) by ring,
    Real.exp_add,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right w (Real.exp_pos _).le

theorem narrow_approx (hL : 0 < L) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Test, ∀ a : Part L, |moment a.val 1 - obs g a.val| ≤ ε := by
  let δ := ε/L
  have hd : 0 < δ := div_pos he hL
  obtain ⟨R,_,outside⟩ := narrow_exterior hd
  obtain ⟨u,eq,_,cc,bd⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc (a := -R) (b := R)) isClosed_empty (disjoint_empty _)
  let g : Test := ⟨⟨fun x => u x * heatKernel 1 x,
    u.continuous.mul (continuous_heatKernel zero_lt_one)⟩, cc.mul_right⟩
  refine ⟨g,fun a => ?_⟩
  have e (x : ℝ) : ‖heatKernel 1 x - g x‖ ≤ δ * heatKernel 128 x := by
    change ‖heatKernel 1 x - u x * heatKernel 1 x‖ ≤ _
    rw [Real.norm_of_nonneg (sub_nonneg.mpr
      (mul_le_of_le_one_left (heatKernel_nonneg _ _) (bd x).2))]
    by_cases hx : x ∈ Icc (-R) R
    · rw [show u x = 1 from eq hx,one_mul,sub_self]
      exact mul_nonneg hd.le (heatKernel_nonneg _ _)
    exact (sub_le_self _ (mul_nonneg (bd x).1 (heatKernel_nonneg _ _))).trans (outside x hx)
  rw [moment,obs,← integral_sub (moment_int _ zero_lt_one) g.integrable,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((moment_int a.val (by norm_num : (0:ℝ)<128)).const_mul δ)
    (ae_of_all _ e)).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (show moment a.val 128 ≤ L from a.property) hd.le).trans_eq
    (div_mul_cancel₀ ε hL.ne')

theorem resolvent_probe_modulus {d : Metrics} (v : VagueMetrics d) :
    Equi d (fun _ => restoreZero 0 J) := by
  intro L hL
  let _ := d L hL
  change Vague.modulus (finite L) (Vague.restrict (fun _ => restoreZero 0 J) L)
  intro ε he
  have ep : 0 < ε/4 := by positivity
  obtain ⟨g,hg⟩ := narrow_approx hL ep
  obtain ⟨δ,hδ,u⟩ := compact_read (v L hL) g ep
  have eq (a : FM) : restoreZero 0 J a = probe (moment a 1) := by
    by_cases h : a = 0
    · simp [h,probe]
    exact restoreZero_val J ⟨a,h⟩
  refine ⟨δ,hδ,fun a b h _ => ?_⟩
  change dist (restoreZero 0 J a.val) (restoreZero 0 J b.val) < ε
  rw [Real.dist_eq,eq,eq]
  apply lt_of_le_of_lt (probe_lipschitz (Vague.z_nonneg a.val) (Vague.z_nonneg b.val))
  change |moment a.val 1 - moment b.val 1| < ε
  have z := hg b
  rw [abs_sub_comm] at z
  linarith only [he,hg a,z,u a b h,
    abs_sub_le (moment a.val 1) (obs g a.val) (moment b.val 1),
    abs_sub_le (obs g a.val) (obs g b.val) (moment b.val 1)]

theorem small_state (hL : 0 < L) {B ε δ : ℝ} (hb : 0 ≤ B) (he : 0 < ε) (hd : 0 < δ)
    {m : ℕ} {g : Fin m → ℝ → ℝ} (cg : ∀ i, Continuous (g i))
    (sg : ∀ i, HasCompactSupport (g i)) :
    ∃ x : State, Y x ≤ L ∧ B * V x ≤ ε ∧ ∀ i, |test (g i) x| < δ := by
  choose A hA bound using fun i => test_bound (cg i) (sg i)
  have t : ∀ᶠ d : ℝ in 𝓝 0, ∀ i, A i * d < δ := by
    apply eventually_all.mpr
    intro i
    exact (continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (show A i * (0:ℝ) < δ by simpa using hd))
  have u : ∀ᶠ d : ℝ in 𝓝 0, B * d ^ (1/4:ℝ) < ε := by
    have c : Continuous (fun y : ℝ => B * y ^ (1/4:ℝ)) :=
      continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by norm_num)))
    exact c.continuousAt.eventually (gt_mem_nhds
      (show B * (0:ℝ) ^ (1/4:ℝ) < ε by simpa using he))
  obtain ⟨d,dp,dl,td,ud⟩ := (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < L ∧
      (∀ i, A i*d < δ) ∧ B * d ^ (1/4:ℝ) < ε from
    (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    (((gt_mem_nhds hL : ∀ᶠ d in 𝓝 (0:ℝ), d < L).and (t.and u)).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨x,hx⟩ := tiny_target dp
  refine ⟨x,(hx.trans dl).le,le_trans ?_ ud.le,fun i => (bound i x).trans_lt
    ((mul_le_mul_of_nonneg_left hx.le (hA i)).trans_lt (td i))⟩
  exact mul_le_mul_of_nonneg_left ((weight_le yp zn (1/4) 8 x).trans
    (Real.rpow_le_rpow (yp x).le hx.le (by norm_num))) hb

theorem lift_test_control {d : Metrics} (v : VagueMetrics d)
    {u : ℕ → State → ℝ} {B : ℝ} (hb : 0 ≤ B) (bound : ∀ n x, |u n x| ≤ B * V x)
    (control : ∀ L : ℝ, 0 < L → ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (g : Fin m → ℝ → ℝ) (δ : ℝ), 0 < δ ∧
        (∀ i, Continuous (g i)) ∧ (∀ i, HasCompactSupport (g i)) ∧
        ∀ μ, Y μ ≤ L → ∀ ν, Y ν ≤ L →
          (∀ i, |test (g i) μ - test (g i) ν| < δ) → ∀ n, |u n μ - u n ν| ≤ ε) :
    Equi d (fun n => restoreZero 0 (u n)) := by
  intro L hL
  let _ := d L hL
  change Vague.modulus (finite L) (Vague.restrict (fun n => restoreZero 0 (u n)) L)
  intro ε he
  have ep : 0 < ε/4 := by positivity
  obtain ⟨m,g,δ,hd,cg,sg,close⟩ := control L hL _ ep
  have dp : 0 < δ/4 := by positivity
  obtain ⟨x,hx,small,tx⟩ := small_state hL hb ep dp cg sg
  have approx (a : Part L) :
      ∃ y : State, Y y ≤ L ∧
        (∀ i, |test (g i) y - obs (g i) a.val| < δ/4) ∧
        (∀ n, |u n y - restoreZero 0 (u n) a.val| ≤ ε/4) := by
    by_cases ha : a.val = 0
    · rw [ha]
      refine ⟨x,hx,fun i => ?_,fun n => ?_⟩
      · have z : obs (g i) 0 = 0 := by
          change (∫ z, g i z ∂(0 : Measure ℝ)) = 0
          simp
        rw [z,sub_zero]
        exact tx i
      · rw [restoreZero_zero,sub_zero]
        exact (bound n x).trans small
    let y : State := ⟨a.val,ha⟩
    refine ⟨y,a.property,fun i => ?_,fun n => ?_⟩
    · change |test (g i) y - test (g i) y| < δ/4
      rwa [sub_self,abs_zero]
    · change |u n y - restoreZero 0 (u n) y.val| ≤ ε/4
      rw [restoreZero_val,sub_self,abs_zero]
      exact ep.le
  let G : Fin m → Test := fun i => ⟨⟨g i,cg i⟩,sg i⟩
  choose t pt kt using fun i => compact_read (v L hL) (G i) dp
  have e : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, s < t i :=
    eventually_all.mpr fun i => gt_mem_nhds (pt i)
  obtain ⟨s,sp,st⟩ := (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ ∀ i, s < t i from
    (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
      (e.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨s,sp,fun a b h n => ?_⟩
  obtain ⟨y,hy,ty,uy⟩ := approx a
  obtain ⟨z,hz,tz,uz⟩ := approx b
  have pair (i) : |test (g i) y - test (g i) z| < δ := by
    have h' : |obs (g i) a.val - obs (g i) b.val| < δ/4 := kt i a b (h.trans (st i))
    have z' := tz i
    rw [abs_sub_comm] at z'
    linarith only [hd,ty i,z',h',
      abs_sub_le (test (g i) y) (obs (g i) a.val) (test (g i) z),
      abs_sub_le (obs (g i) a.val) (obs (g i) b.val) (test (g i) z)]
  change dist (restoreZero 0 (u n) a.val) (restoreZero 0 (u n) b.val) < ε
  rw [Real.dist_eq]
  have y' := uy n
  rw [abs_sub_comm] at y'
  linarith only [he,y',uz n,close y hy z hz pair n,
    abs_sub_le (restoreZero 0 (u n) a.val) (u n y) (restoreZero 0 (u n) b.val),
    abs_sub_le (u n y) (u n z) (restoreZero 0 (u n) b.val)]

/-- The finite tests in the ordinary physical interface yield metric
equicontinuity for all states, including the omitted state. -/
theorem level_smoothing_of_tests {d : Metrics} (v : VagueMetrics d)
    (sm : testSmoothing P θ) {D : ℝ} (hd : 0 ≤ D)
    (iv : ∀ x, Integrable V (P x)) (step : ∀ x, act P V x ≤ D * V x) :
    LevelSmoothing P θ d := by
  intro f A mf bd
  have ha : 0 ≤ A := by
    obtain ⟨_,_,h,k,p,_⟩ := bd 0
    exact (add_nonneg h k).trans p
  refine lift_test_control v (mul_nonneg ha hd) ?_ ?_
  · intro n x
    obtain ⟨N,T,hn,ht,h,b,_⟩ := bd n
    have na : N ≤ A := (le_add_of_nonneg_right ht).trans h
    rw [act,← Real.norm_eq_abs,mul_assoc]
    refine (norm_integral_le_of_norm_le ((iv x).const_mul A)
      (ae_of_all _ fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact (b y).trans (mul_le_mul_of_nonneg_right na (weight_pos yp zn (1/4) 8 y).le)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (step x) ha
  intro L hL ε he
  obtain ⟨m,g,δ,dp,c,s,t⟩ := sm f A mf bd L hL ε he
  exact ⟨m,g,δ,dp,fun i => (c i).continuous,s,t⟩

end SHEUnified.EigenBridge
end

/-! One increasing index map for weighted convergence and uniform convergence
on all compact vague levels of locally finite measures. -/

noncomputable section
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory (Kernel)
open Unified.Local17 Unified.Local17.Physical
open Unified.Theory06
open Unified.Theory06.Vague (Part Test embed Chart)
open SHEUnified.R5B
open scoped Topology ENNReal ContDiff
namespace SHEUnified.EigenBridge
variable {P : Kernel State State} {θ q r M C L : ℝ}


def liftSeq (f : ℕ → State → ℝ) (n : ℕ) := restoreZero 0 (f n)

theorem weight_agrees (x : State) : V x = Vague.V x.val := weight_formula x

theorem box_agrees (x : State) (L : ℝ) : x ∈ box Y Z L ↔ Vague.box L x.val :=
  and_comm

theorem lift_bound {f : ℕ → State → ℝ} {B : ℝ}
    (bd : ∀ n x, |f n x| ≤ B * V x) : Vague.familyBound (liftSeq f) B := by
  intro n
  refine ⟨restoreZero_zero _,Vague.norm_bound (fun x => ?_)⟩
  rw [Vague.ratio,liftSeq,restoreZero_val,← weight_agrees]
  exact (div_le_iff₀ (weight_pos yp zn (1/4) 8 x)).mpr (bd n x)

theorem lift_tail {f : ℕ → State → ℝ}
    (tail : RelativeDecay Y Z (fun n x => |f n x|)) : Vague.Tail (liftSeq f) := by
  intro ε he
  filter_upwards [tail ε he] with L h n x hx
  rw [Vague.ratio,liftSeq,restoreZero_val,← weight_agrees]
  exact (div_le_iff₀ (weight_pos yp zn (1/4) 8 x)).mpr
    (h n x (mt (box_agrees x L).mp hx))

theorem weighted_of_lift {f : ℕ → State → ℝ} {g : FM → ℝ} {B : ℝ}
    (bd : Vague.familyBound (liftSeq f) B)
    (bg : Vague.boundedV g)
    (lim : Tendsto (fun n => Vague.normV (liftSeq f n - g)) atTop (𝓝 0)) :
    WeightedLimit V f (fun x => g x.val) := by
  intro ε he
  filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn x
  have t := (Vague.ratio_le (Vague.bounded_sub (bd n).2.1 bg) x).trans (le_of_lt hn)
  rw [Vague.ratio,Pi.sub_apply,liftSeq,restoreZero_val,← weight_agrees] at t
  exact (div_le_iff₀ (weight_pos yp zn (1/4) 8 x)).mp t

/-- This uses the same subsequence in *both* conclusions, including the
extensions of the original sequence before restriction to the subsequence. -/
theorem select_weighted {d : Metrics} (v : VagueMetrics d)
    {f : ℕ → State → ℝ} (eq : Equi d (liftSeq f)) {B : ℝ}
    (bd : ∀ n x, |f n x| ≤ B * V x)
    (tail : RelativeDecay Y Z (fun n x => |f n x|)) :
    ∃ (φ : ℕ → ℕ) (F : State → ℝ), StrictMono φ ∧ WeightedLimit V (f ∘ φ) F ∧
      Vague.uniformExtensions embed (liftSeq f ∘ φ) (restoreZero 0 F) ∧
      Simultaneous d (liftSeq f) φ (restoreZero 0 F) := by
  have u := all_moduli v eq
  have b := lift_bound bd
  obtain ⟨φ,hφ,g,z,bg,_,_,ext,_,t⟩ := Vague.compact_finite u b (lift_tail tail)
  let F := fun x : State => g x.val
  have e : restoreZero 0 F = g := by
    funext x
    by_cases h : x = 0
    · rw [h,restoreZero_zero,z]
    exact restoreZero_val F ⟨x,h⟩
  refine ⟨φ,F,hφ,weighted_of_lift (f := f ∘ φ) (B := B) (fun n => b (φ n)) bg t,?_⟩
  rw [e]
  exact ⟨ext,simultaneous_extensions v u ext⟩

/-- The zero extensions satisfy the same affine identity. -/
theorem normalized_equi {d : Metrics} (v : VagueMetrics d)
    {f : ℕ → State → ℝ} {l D : ℕ → ℝ} (hr : 0 < r)
    (hl : ∀ n, r < l n) (hd : ∀ n, 1 ≤ D n)
    (recn : ∀ n x, f n x = J x / D n + (l n)⁻¹ * act P (f n) x)
    (e : Equi d (fun n => restoreZero 0 (act P (f n)))) : Equi d (liftSeq f) := by
  have eq (n) (x : FM) : liftSeq f n x =
      restoreZero 0 J x / D n + (l n)⁻¹ * restoreZero 0 (act P (f n)) x := by
    by_cases h : x = 0
    · simp [h,liftSeq]
    let y : State := ⟨x,h⟩
    change restoreZero 0 (f n) y.val =
      restoreZero 0 J y.val / D n + (l n)⁻¹ * restoreZero 0 (act P (f n)) y.val
    rw [restoreZero_val,restoreZero_val,restoreZero_val,recn]
  intro L hL
  let _ := d L hL
  change Vague.modulus (finite L) (Vague.restrict (liftSeq f) L)
  intro ε he
  obtain ⟨s,sp,small⟩ := resolvent_probe_modulus v L hL (ε/2) (half_pos he)
  obtain ⟨t,tp,close⟩ := e L hL (r * (ε/2)) (by positivity)
  refine ⟨min s t,lt_min sp tp,fun a b h n => ?_⟩
  have j := small a b (lt_min_iff.mp h).1 0
  have p := close a b (lt_min_iff.mp h).2 n
  let u := restoreZero 0 J
  let w := restoreZero 0 (act P (f n))
  change dist (u a.val) (u b.val) < _ at j
  change dist (w a.val) (w b.val) < _ at p
  rw [Real.dist_eq] at j p
  have hj : |(u a.val - u b.val) / D n| < ε/2 := by
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le (hd n))]
    exact (div_le_self (abs_nonneg _) (hd n)).trans_lt j
  have hp : |(l n)⁻¹ * (w a.val - w b.val)| < ε/2 := by
    have lp := hr.trans (hl n)
    rw [abs_mul,abs_of_pos (inv_pos.mpr lp),inv_mul_lt_iff₀ lp]
    exact p.trans_le (mul_le_mul_of_nonneg_right (hl n).le (half_pos he).le)
  change dist (liftSeq f n a.val) (liftSeq f n b.val) < ε
  rw [Real.dist_eq,eq,eq,add_sub_add_comm,← sub_div,← mul_sub]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hj hp).trans_eq (add_halves ε))

end SHEUnified.EigenBridge
end

/-! Apply the compactness argument to the normalized resolvents. -/

noncomputable section
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory (Kernel)
open Unified.Local17 Unified.Local17.Physical
open Unified.Theory06
open Unified.Theory06.Vague (Part Test embed Chart)
open SHEUnified.R5B
open scoped Topology ENNReal ContDiff
namespace SHEUnified.EigenBridge
variable {P : Kernel State State} {θ q r M C L : ℝ}


theorem resolvent_uniform_subsequence {d : Metrics} (v : VagueMetrics d)
    (smooth : LevelSmoothing P θ d) (sub : ∀ x, P x univ ≤ 1)
    (iv : ∀ x, Integrable V (P x)) (hr : 0 < r)
    {l D : ℕ → ℝ} {h : ℕ → State → ℝ}
    (tl : Tendsto l atTop (𝓝 r)) (td : Tendsto D atTop atTop)
    (seq : ∀ n, admissibleSum P Y Z r (l n) (D n) (h n))
    {T : ℝ} (ht : 0 ≤ T)
    (osc : ∀ n, Osc (modulus Y cost θ) (normalize (D n) (h n)) T)
    (tail : RelativeDecay Y Z (fun n => normalize (D n) (h n))) :
    let f := fun n => normalize (D n) (h n)
    ∃ (φ : ℕ → ℕ) (F : State → ℝ), StrictMono φ ∧ WeightedLimit V (f ∘ φ) F ∧
      Vague.uniformExtensions embed (liftSeq f ∘ φ) (restoreZero 0 F) ∧
      Simultaneous d (liftSeq f) φ (restoreZero 0 F) ∧
      Measurable F ∧ HasWeightedNorm V F 1 ∧ Osc (modulus Y cost θ) F T ∧
      RelativeDecay Y Z (fun _ : Unit => F) ∧
      ∀ x, 0 ≤ F x ∧ F x ≤ V x ∧ Integrable F (P x) ∧ act P F x = r * F x := by
  let f := fun n => normalize (D n) (h n)
  have hv : ∀ x, 0 < V x := weight_pos yp zn (1/4) 8
  have mj : Measurable J := measurable_probe mz
  have hj (x) : 0 ≤ J x := (probe_bounds (zn x)).1
  have ij := probe_iterable mz zn sub
  have pt (n) := (seq n).2.2.2.pointwise hv
  have dp (n) := zero_lt_one.trans_le (seq n).2.1
  have lp (n) := hr.trans (seq n).1
  have mf (n) : Measurable (f n) :=
    (measurable_of_tendsto_metrizable (fun i => measurable_sums mj i)
      (tendsto_pi_nhds.mpr (pt n))).div_const _
  have bd (n x) : |f n x| ≤ 1 * V x :=
    ((seq n).2.2.1.normalize_one (dp n)).bound hv x
  have cb (n) : CombinedBound V (modulus Y cost θ) (f n) (1+T) :=
    ⟨1,T,zero_le_one,ht,le_rfl,bd n,osc n⟩
  have nn (n x) : 0 ≤ f n x := by
    obtain ⟨lo,le,_⟩ := normalized_bounds hv hj (lp n) (dp n) (seq n).2.2.1 (pt n) 0 x
    exact lo.trans le
  have recn (n x) : f n x = J x / D n + (l n)⁻¹ * act P (f n) x :=
    normalized_recursion mj hj hv iv ij (lp n) (dp n) (seq n).2.2.1 (pt n) x
  have eq := normalized_equi (l := l) (D := D) v hr
    (fun n => (seq n).1) (fun n => (seq n).2.1) recn (smooth f (1+T) mf cb)
  have ta : RelativeDecay Y Z (fun n x => |f n x|) := by
    simp_rw [abs_of_nonneg (nn _ _)]
    exact tail
  obtain ⟨φ,F,hφ,w,u,t⟩ := select_weighted v eq bd ta
  obtain ⟨meas,one,eig⟩ := extracted_resolvent_eigen (l := l ∘ φ)
    (D := D ∘ φ) (h := h ∘ φ) hv iv mj hj ij hr
    (fun i => (seq (φ i)).1) (fun i => (seq (φ i)).2.1)
    (tl.comp hφ.tendsto_atTop) (td.comp hφ.tendsto_atTop)
    (fun i => (seq (φ i)).2.2.1) (fun i => (seq (φ i)).2.2.2) w
  have pl := w.pointwise hv
  have decay : RelativeDecay Y Z (f ∘ φ) := by
    intro ε hp
    filter_upwards [tail ε hp] with L hL i
    exact hL (φ i)
  exact ⟨φ,F,hφ,w,u,t,meas,one,osc_limit pl (fun i => osc (φ i)),decay_limit decay pl,eig⟩

end SHEUnified.EigenBridge
end

/-! The original killed transition. No eigenfunction, normalized subsequence,
or compactness of the finite states is part of the data. -/

noncomputable section
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory (Kernel)
open Unified.Local17 Unified.Local17.Physical
open Unified.Theory06
open Unified.Theory06.Vague (Part Test embed Chart)
open SHEUnified.R5B
open scoped Topology ENNReal ContDiff
namespace SHEUnified.EigenBridge
variable {P : Kernel State State} {θ q r M C L : ℝ}

variable {K : Law} {k b : ℝ}

theorem drift_on_box (hm : 0 < M) (hq : 0 ≤ q)
    (iv : ∀ x, Integrable V (P x)) {D : ℝ}
    (hd : 0 ≤ D) (bd : ∀ x, act P V x ≤ D * V x)
    (off : ∀ x ∉ box Y Z M, act P V x ≤ q * V x) :
    ∃ C : ℝ, 0 < C ∧ MainDrift P q M C := by
  refine ⟨1+D*M^(1/4:ℝ),by positivity,fun x => ?_⟩
  have nn : ∀ x, 0 ≤ V x := fun x => (weight_pos yp zn (1/4) 8 x).le
  rw [K5.Resolvent.positiveAct,← ofReal_integral_eq_lintegral_ofReal
    (iv x) (ae_of_all _ nn)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hx : x ∈ box Y Z M
  · rw [indicator_of_mem hx,mul_one]
    have ub : V x ≤ M^(1/4:ℝ) := (weight_agrees x).le.trans (Vague.v_upper hx.1)
    exact ((bd x).trans (mul_le_mul_of_nonneg_left ub hd)).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_left (mul_nonneg hq (nn x))))
  rw [indicator_of_notMem hx,mul_zero,add_zero]
  exact off x hx

theorem floors_of_boxes {F : State → ℝ} (pos : positiveBoxes (restoreZero 0 F)) :
    Floors F := by
  intro L hL
  obtain ⟨a,hp,low⟩ := pos L hL
  refine ⟨a,hp,fun x hx => ?_⟩
  exact (low x.val ⟨hx.2,hx.1⟩).trans_eq (restoreZero_val F x)

/-- Given any right-approaching sequence, take one tail on which every
resolvent is admissible. Both translations are strict and preserve the limit. -/
theorem admissible_tail (sub : ∀ x, P x univ ≤ 1) (iy : ∀ x, Integrable Y (P x))
    {η : ℝ} (hm : 0 < M) (hq : 0 ≤ q) (hc : 0 < C) (he : η ∈ Ioo (0:ℝ) 1)
    (mean : ∀ x, act P Y x ≤ C * Z x ^ (1-η) * Y x ^ η)
    (off : ∀ x ∉ box Y Z M, act P V x ≤ q * V x)
    (rad : radiusLimit P r) (hr : q < r)
    {l : ℕ → ℝ} (tl : Tendsto l atTop (𝓝[>] r)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (l ∘ σ) atTop (𝓝 r) ∧
      Tendsto (height P ∘ l ∘ σ) atTop atTop ∧
      ∀ n, admissibleSum P Y Z r (l (σ n)) (height P (l (σ n))) (resolvent P J (l (σ n))) := by
  let _ : Nonempty State := inhabited_state
  obtain ⟨B,bp,drift⟩ := box_drift sub iy hm hq hc he mean off
  obtain ⟨_,_,bj⟩ := probe_main
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tl.eventually self_mem_nhdsWithin)
  let τ := fun n : ℕ => n + N
  have st : StrictMono τ := fun _ _ h => Nat.add_lt_add_right h N
  have ht (n) : r < l (τ n) := hN _ (Nat.le_add_left _ _)
  have t := (tl.mono_right nhdsWithin_le_nhds).comp st.tendsto_atTop
  have divg (n) := positive_resolvent_divergence
    (V := V) (J := J) (measurable_weight my mz (1/4) 8) (weight_pos yp zn (1/4) 8)
    (measurable_probe mz) (fun x => (probe_bounds (zn x)).1) bj hq bp drift rad hr (ht n)
  have td : Tendsto (height P ∘ l ∘ τ) atTop atTop :=
    norm_tendsto_atTop (hq.trans_lt hr) hr bp ht t (fun n => (divg n).2.2)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (td.eventually (eventually_ge_atTop 1))
  let ι := fun n : ℕ => n + R
  have si : StrictMono ι := fun _ _ h => Nat.add_lt_add_right h R
  exact ⟨τ ∘ ι,st.comp si,t.comp si.tendsto_atTop,td.comp si.tendsto_atTop,fun n =>
    ⟨ht (ι n),hR _ (Nat.le_add_left R n),(divg (ι n)).2.1,(divg (ι n)).1⟩⟩

/-- The physical witness belongs to the given right-approaching sequence.
The same indices give both the norm limit and the compatible uniform
extensions. The readQ equality in discreteLimit is also valid at zero. -/
theorem resolvent_positive_subsequence
    (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (ht : θ ∈ Ioo (0:ℝ) 1) (hm : 0 < M) (hq : 0 ≤ q)
    (hr : q < radius (transition K k b))
    (off : ∀ x ∉ box Y Z M, act (transition K k b) V x ≤ q * V x)
    (aux : ∀ u ∈ ({1/8,3/8} : Set ℝ), ∀ x ∉ box Y Z M,
      act (transition K k b) (auxWeight Y Z u) x ≤ q * auxWeight Y Z u x)
    (sm : Smoothing (transition K k b) V (modulus Y cost θ))
    (vague : testSmoothing (transition K k b) θ) (access : zoomAccess K k b)
    {l : ℕ → ℝ} (tl : Tendsto l atTop (𝓝[>] (radius (transition K k b)))) :
    let P := transition K k b
    let r := radius P
    ∃ (φ : ℕ → ℕ) (F : State → ℝ), StrictMono φ ∧
      WeightedLimit V (normalized P ∘ l ∘ φ) F ∧
      Vague.uniformExtensions embed (liftSeq (normalized P ∘ l ∘ φ)) (restoreZero 0 F) ∧
      discreteLimit K k b r θ F ∧ positiveBoxes (restoreZero 0 F) ∧
      @Measurable State ℝ (borel State) inferInstance F ∧
      (∃ A, 0 ≤ A ∧ K5.Resolvent.semi θ F ≤ ENNReal.ofReal A) ∧
      (∃ g, ExtendsOn charts (restoreZero 0 F) g) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∀ x,
        Integrable ((act P)^[n] V) (P x) ∧
        (act P)^[n] V x ≤ q ^ n * V x + B * r ^ n * F x := by
  let P := transition K k b
  let r := radius P
  have rp : 0 < r := hq.trans_lt hr
  have rad := radius_limit hb law hm hq off
  obtain ⟨sub,iy,mean⟩ := act_bound hb law k
  have cp := mul_pos (Real.rpow_pos_of_pos hb.1 (-k)) (price_pos hb.1)
  obtain ⟨iv,D,hd,step⟩ := drift_step hb law hm hq off
  obtain ⟨σ,hs,ts,td,seq⟩ := admissible_tail sub iy hm hq cp (exponent_mem hb)
    mean off rad hr tl
  have eq := level_smoothing_of_tests charts_vague vague hd iv step
  let t := l ∘ σ
  let H := resolvent P J ∘ t
  let D' := height P ∘ t
  obtain ⟨⟨T,tp,osc⟩,tail⟩ := normalized_resolvent_bounds
    (l := t) (D := D') (h := H) my mz yp zp narrow_le ht cost_nonneg cost_controls
    sub hq hr hm sm aux cp (exponent_mem hb) iy mean seq
  obtain ⟨ψ,F,hψ,w,ext,simul,mf,one,oscF,tailF,eig⟩ :=
    resolvent_uniform_subsequence (l := t) (D := D') (h := H)
      charts_vague eq sub iv rp ts td seq tp (fun i => (osc i).1) tail
  let φ := σ ∘ ψ
  have lim : discreteLimit K k b r θ F :=
    ⟨⟨l ∘ φ,fun i => (seq (ψ i)).1,ts.comp hψ.tendsto_atTop,td.comp hψ.tendsto_atTop,w⟩,
      mf,one,⟨T,tp,oscF⟩,tailF,eig,restore_meas mf,restoreZero_zero F,
      unit_eigen hb.1 (law 0) mf (fun x => (eig x).2.2.2)⟩
  have pos := positive_boxes access vague rp law lim
  obtain ⟨_,g,_,agree,_⟩ := simul
  obtain ⟨C,hc,main⟩ := drift_on_box hm hq iv hd step off
  exact ⟨φ,F,hs.comp hψ,w,ext,lim,pos,weak_measurable_state mf,
    ⟨T,tp,(K5.Resolvent.semi_iff tp).mpr oscF⟩,⟨g,agree⟩,
    powers hq hr hm hc main (floors_of_boxes pos) eig⟩

end SHEUnified.EigenBridge
end

/-! The manuscript's suprema and infima, including the full zero-extended
seminorm, on the weak Borel kernel of nonzero finite measures. -/

noncomputable section
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory (Kernel)
open Unified.Local17 Unified.Local17.Physical
open Unified.Theory06
open Unified.Theory06.Vague (Part Test embed Chart)
open SHEUnified.R5B
open scoped Topology ENNReal
namespace SHEUnified.EigenBridge
variable {P : Kernel State State} {θ q r M C L : ℝ}


open SHEUnified.K5.Resolvent
variable {F : State → ℝ}

theorem norm_eq_one (unit : HasWeightedNorm V F 1) :
    weightedNorm V F = 1 ∧ vNorm F = 1 := by
  have le := (norm_iff (show (0:ℝ) ≤ 1 from zero_le_one)).mpr (unit.bound v_pos)
  rw [ENNReal.ofReal_one] at le
  have fin := (le.trans_lt ENNReal.one_lt_top).ne
  have eq := unit.unique (has_norm fin)
  refine ⟨IsLUB.sSup_eq unit,le_antisymm le ?_⟩
  exact (ENNReal.ofReal_one.symm.le.trans
    ((ENNReal.ofReal_le_iff_le_toReal fin).mpr eq.le))

theorem inf_box (pos : Floors F) (hL : 0 < L) (ne : (box Y Z L).Nonempty) :
    0 < sInf (F '' box Y Z L) := by
  obtain ⟨a,ha,low⟩ := pos L hL
  refine ha.trans_le (le_csInf (ne.image F) ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact low x hx

theorem sup_tail (nn : ∀ x, 0 ≤ F x) (dec : RelativeDecay Y Z (fun _ : Unit => F)) :
    Tendsto (fun L : ℝ => ⨆ x : {x // x ∉ box Y Z L}, F x.val / V x.val) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [dec (ε/2) (half_pos he)] with L h
  let f := fun x : {x // x ∉ box Y Z L} => F x.val / V x.val
  have up : iSup f ≤ ε/2 := by
    apply Real.iSup_le _ (half_pos he).le
    intro x
    exact (div_le_iff₀ (v_pos x.val)).mpr (h () x.val x.property)
  have low : 0 ≤ iSup f := Real.iSup_nonneg (f := f)
    (fun x => div_nonneg (nn x.val) (v_pos x.val).le)
  change dist (iSup f) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg low]
  exact up.trans_lt (half_lt_self he)

/-- The choice of metric on a positive level is immaterial. For all real
levels we additionally exhibit continuity in the canonical chart metric. -/
theorem extension_all_levels {d : Metrics} (v : VagueMetrics d) {G : ∀ L, S L → ℝ}
    (e : ExtendsOn d (restoreZero 0 F) G) :
    ∀ L : ℝ, let _ := levelMetric L; Continuous (G L) := by
  intro L
  let _ := levelMetric L
  by_cases h : 0 < L
  · apply continuous_iff_seqContinuous.mpr
    intro s x ts
    have vg := (vague_level_metric_equiv L s x).mp ts
    have cv : let _ := d L h; SeqContinuous (G L) := by
      let _ := d L h
      exact continuous_iff_seqContinuous.mp (e.1 L h)
    exact cv ((v L h s x).mpr vg)
  have z (a : Part L) : a.val = 0 := by
    by_contra hn
    exact h ((Vague.y_pos hn).trans_le a.property)
  have single : Subsingleton (S L) := by
    constructor
    intro x y
    obtain ⟨a,ta⟩ := Vague.approx_dense
      (vague_uniform_metric_transfer (vague_level_metric_equiv L)).2.1 x
    obtain ⟨b,tb⟩ := Vague.approx_dense
      (vague_uniform_metric_transfer (vague_level_metric_equiv L)).2.1 y
    have same : a = b := funext fun n => Subtype.ext ((z (a n)).trans (z (b n)).symm)
    rw [same] at ta
    exact tendsto_nhds_unique ta tb
  apply continuous_iff_seqContinuous.mpr
  intro s x _
  exact tendsto_const_nhds.congr (fun n => congrArg (G L) (single.elim x (s n)))

/-- Positive majorants for the two drift constants can be chosen internally.
If the original box contains a point, its Y coordinate forces M > 0. -/
theorem positive_majorants {η : ℝ} (main : MainDrift P q M C) (aux : Drift P q M C)
    (mix : Mixed P C η) :
    ∃ M' C' : ℝ, 0 < M' ∧ 0 < C' ∧ MainDrift P q M' C' ∧ Drift P q M' C' ∧ Mixed P C' η := by
  let M' := max M 1
  let C' := max C 1
  have mp : 0 < M' := zero_lt_one.trans_le (le_max_right _ _)
  have cp : 0 < C' := zero_lt_one.trans_le (le_max_right _ _)
  have le : C ≤ C' := le_max_left _ _
  have bound (x : State) :
      C * (box Y Z M).indicator (fun _ => (1:ℝ)) x ≤
      C' * (box Y Z M').indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ box Y Z M
    · have hm := (yp x).trans_le hx.1
      have h : x ∈ box Y Z M' :=
        ⟨hx.1.trans (le_max_left _ _),(inv_anti₀ hm (le_max_left _ _)).trans hx.2⟩
      rw [indicator_of_mem hx,indicator_of_mem h,mul_one,mul_one]
      exact le
    rw [indicator_of_notMem hx,mul_zero]
    exact mul_nonneg cp.le (indicator_nonneg (fun _ _ => zero_le_one) _)
  refine ⟨M',C',mp,cp,fun x =>
    (main x).trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (bound x))),fun u hu x =>
    (aux u hu x).trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (bound x))),fun x => ?_⟩
  exact (mix x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg (zn x) _))
    (Real.rpow_nonneg (yp x).le _)))

/-- Direct statement with the infimum on nonempty boxes and the actual
relative supremum off the box. The kernel's sigma algebra is the weak
Borel one by Unified.Local17.Physical.state_eq_weak. -/
theorem positive_discrete_zoom_eigenfunction_paper {η : ℝ} (P : Kernel State State)
    (sub : ∀ x, P x univ ≤ 1) (hq : 0 ≤ q) (hr : q < r)
    (he : η ∈ Ioo (0:ℝ) 1) (ht : θ ∈ Ioo (0:ℝ) 1)
    (cv : Converges P r)
    (divg : Tendsto (fullNorm P) (𝓝[>] r) atTop)
    (main : MainDrift P q M C) (aux : Drift P q M C) (mix : Mixed P C η)
    (reg : Regularity P θ) {d : Metrics} (top : InducesVague d)
    (smooth : LevelSmoothing P θ d) (access : FixedLevelAccess P) :
    ∃ F : State → ℝ, @Measurable State ℝ (borel State) inferInstance F ∧
      weightedNorm V F = 1 ∧ vNorm F = 1 ∧ semi θ F < ∞ ∧
      (∀ x, 0 ≤ F x ∧ Integrable F (P x) ∧ act P F x = r * F x) ∧
      (∀ L : ℝ, 0 < L → (box Y Z L).Nonempty → 0 < sInf (F '' box Y Z L)) ∧
      (∃ G, ExtendsOn d (restoreZero 0 F) G ∧
         ∀ L : ℝ, let _ := levelMetric L; Continuous (G L)) ∧
      Tendsto (fun L : ℝ => ⨆ x : {x // x ∉ box Y Z L}, F x.val / V x.val) atTop (𝓝 0) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∀ x, Integrable ((act P)^[n] V) (P x) ∧
        (act P)^[n] V x ≤ q ^ n * V x + B * r ^ n * F x := by
  have v : VagueMetrics d := by
    intro L h
    let _ := d L h
    exact vague_iff_inducing.mpr (top L h)
  obtain ⟨_,_,hm,hc,main',aux',mix'⟩ := positive_majorants main aux mix
  obtain ⟨F,mf,one,⟨_,_,hs⟩,eig,pos,⟨G,e⟩,tail,pw⟩ :=
    positive_discrete_zoom_eigenfunction P sub hq hr hm hc he ht cv divg main' aux' mix' reg
      v smooth access
  obtain ⟨n,w⟩ := norm_eq_one one
  exact ⟨F,weak_measurable_state mf,n,w,hs.trans_lt ENNReal.ofReal_lt_top,
    fun x => ⟨(eig x).1,(eig x).2.2.1,(eig x).2.2.2⟩,
    fun _ => inf_box pos,⟨G,e,extension_all_levels v e⟩,sup_tail (fun x => (eig x).1) tail,pw⟩

end SHEUnified.EigenBridge
end

/-! Uniformity in the right parameter on each fixed box. -/

noncomputable section
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory (Kernel)
open Unified.Local17 Unified.Local17.Physical
open Unified.Theory06
open Unified.Theory06.Vague (Part Test embed Chart)
open SHEUnified.R5B
open scoped Topology ENNReal ContDiff
namespace SHEUnified.EigenBridge
variable {P : Kernel State State} {θ q r M C L : ℝ}

variable {K : Law} {k b : ℝ}

/-- The bad sequence is taken before extraction. Its state may depend
on the parameter. Weighted convergence uniformly controls those states. -/
theorem normalized_box_floor
    (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (ht : θ ∈ Ioo (0:ℝ) 1) (hm : 0 < M) (hq : 0 ≤ q)
    (hr : q < radius (transition K k b))
    (off : ∀ x ∉ box Y Z M, act (transition K k b) V x ≤ q * V x)
    (aux : ∀ u ∈ ({1/8,3/8} : Set ℝ), ∀ x ∉ box Y Z M,
      act (transition K k b) (auxWeight Y Z u) x ≤ q * auxWeight Y Z u x)
    (sm : Smoothing (transition K k b) V (modulus Y cost θ))
    (vague : testSmoothing (transition K k b) θ) (access : zoomAccess K k b)
    {L : ℝ} (hL : 0 < L) :
    let P := transition K k b
    let r := radius P
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ ∀ l ∈ Ioo r (r+δ),
      ∀ x ∈ box Y Z L, a ≤ normalized P l x := by
  let P := transition K k b
  let r := radius P
  change ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ ∀ l ∈ Ioo r (r+δ),
    ∀ x ∈ box Y Z L, a ≤ normalized P l x
  by_contra! h
  let e := fun n : ℕ => 1 / ((n : ℝ)+1)
  have ep (n) : 0 < e n := by unfold e; positivity
  have te : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose l hl x hx bad using fun n => h (e n) (e n) (ep n) (ep n)
  have tr : Tendsto (fun n => r+e n) atTop (𝓝 r) := by simpa using te.const_add r
  have tl : Tendsto l atTop (𝓝[>] r) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => (hl n).1⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tr
      (fun n => (hl n).1.le) (fun n => (hl n).2.le)
  obtain ⟨φ,F,hφ,w,_,_,pos,_⟩ :=
    resolvent_positive_subsequence hb law ht hm hq hr off aux sm vague access tl
  obtain ⟨a,ha,low⟩ := floors_of_boxes pos L hL
  let c := L ^ (1/4:ℝ)
  have cp : 0 < c := Real.rpow_pos_of_pos hL _
  have dp := div_pos (half_pos ha) cp
  obtain ⟨n,hn,small⟩ := ((w _ dp).and ((te.comp hφ.tendsto_atTop).eventually
    (gt_mem_nhds (half_pos ha)))).exists
  let y := x (φ n)
  have hy : y ∈ box Y Z L := hx (φ n)
  have vy : V y ≤ c := (weight_agrees y).le.trans (Vague.v_upper hy.1)
  have err : |normalized P (l (φ n)) y - F y| ≤ a/2 :=
    (hn y).trans ((mul_le_mul_of_nonneg_left vy dp.le).trans_eq
      (div_mul_cancel₀ _ cp.ne'))
  have lt : normalized P (l (φ n)) y < a/2 := (bad (φ n)).trans small
  linarith only [(abs_le.mp err).1,lt,low y hy]

/-- In particular the unnormalized resolvents diverge uniformly on every
fixed box. The implication also applies to an empty box. -/
theorem resolvent_box_positivity
    (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (ht : θ ∈ Ioo (0:ℝ) 1) (hm : 0 < M) (hq : 0 ≤ q)
    (hr : q < radius (transition K k b))
    (off : ∀ x ∉ box Y Z M, act (transition K k b) V x ≤ q * V x)
    (aux : ∀ u ∈ ({1/8,3/8} : Set ℝ), ∀ x ∉ box Y Z M,
      act (transition K k b) (auxWeight Y Z u) x ≤ q * auxWeight Y Z u x)
    (sm : Smoothing (transition K k b) V (modulus Y cost θ))
    (vague : testSmoothing (transition K k b) θ) (access : zoomAccess K k b)
    {L : ℝ} (hL : 0 < L) :
    let P := transition K k b
    let r := radius P
    (∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ ∀ l ∈ Ioo r (r+δ),
      ∀ x ∈ box Y Z L, a * height P l ≤ resolvent P J l x) ∧
    (∀ A : ℝ, 0 < A → ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Ioo r (r+δ),
      ∀ x ∈ box Y Z L, A ≤ resolvent P J l x) := by
  let _ : Nonempty State := inhabited_state
  let P := transition K k b
  let r := radius P
  have rp : 0 < r := hq.trans_lt hr
  have gap : 0 < r-q := sub_pos.mpr hr
  have rad := radius_limit hb law hm hq off
  obtain ⟨sub,iy,mean⟩ := act_bound hb law k
  have cp := mul_pos (Real.rpow_pos_of_pos hb.1 (-k)) (price_pos hb.1)
  obtain ⟨B,bp,drift⟩ := box_drift sub iy hm hq cp (exponent_mem hb) mean off
  obtain ⟨_,_,bj⟩ := probe_main
  have growth (l : ℝ) (hl : r < l) : l * (r-q) / (B * (l-r)) ≤ height P l :=
    (positive_resolvent_divergence (V := V) (J := J) (measurable_weight my mz (1/4) 8)
      (weight_pos yp zn (1/4) 8) (measurable_probe mz)
      (fun x => (probe_bounds (zn x)).1) bj hq bp drift rad hr hl).2.2
  obtain ⟨a,δ,ha,hd,low⟩ := normalized_box_floor hb law ht hm hq hr off aux sm vague access hL
  have same (l : ℝ) (hl : l ∈ Ioo r (r+δ)) (x : State) (hx : x ∈ box Y Z L) :
      a * height P l ≤ resolvent P J l x := by
    have hp : 0 < height P l :=
      (div_pos (mul_pos (rp.trans hl.1) gap) (mul_pos bp (sub_pos.mpr hl.1))).trans_le
        (growth l hl.1)
    exact (le_div_iff₀ hp).mp (low l hl x hx)
  refine ⟨⟨a,δ,ha,hd,same⟩,fun A hA => ?_⟩
  let e := a*r*(r-q)/(A*B)
  have ep : 0 < e := div_pos (mul_pos (mul_pos ha rp) gap) (mul_pos hA bp)
  refine ⟨min δ e,lt_min hd ep,fun l hl x hx => ?_⟩
  have le := (lt_min_iff.mp (show l-r < min δ e by linarith only [hl.2]))
  have h : l ∈ Ioo r (r+δ) := ⟨hl.1,by linarith only [le.1]⟩
  apply le_trans _ (same l h x hx)
  apply le_trans _ (mul_le_mul_of_nonneg_left (growth l h.1) ha.le)
  rw [← mul_div_assoc,le_div_iff₀ (mul_pos bp (sub_pos.mpr h.1))]
  calc
    _ = (l-r)*(A*B) := by ring
    _ ≤ a*r*(r-q) := (le_div_iff₀ (mul_pos hA bp)).mp le.2.le
    _ ≤ a*l*(r-q) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.1.le ha.le) gap.le
    _ = _ := by ring

end SHEUnified.EigenBridge
end

/-! Match the access quantifiers for the original physical transition.
The output cut is fixed before the list of tests or their tolerances. -/

noncomputable section
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory (Kernel)
open Unified.Local17 Unified.Local17.Physical
open Unified.Theory06
open Unified.Theory06.Vague (Part Test embed Chart)
open SHEUnified.R5B
open scoped Topology ContDiff
namespace SHEUnified.EigenBridge
variable {P : Kernel State State} {θ q r M C L : ℝ}


theorem transition_fixed_level_access {K : Law} {k b : ℝ}
    (z : zoomAccess K k b) : FixedLevelAccess (transition K k b) := by
  intro L hL ne π
  refine ⟨Y π + 1,le_add_of_nonneg_right zero_le_one,?_⟩
  intro m g c s δ hd
  let ε := min δ (min (Y π) 1)
  have hp : 0 < ε := lt_min hd (lt_min (yp π) one_pos)
  obtain ⟨p,hp',hit⟩ := z L hL ne π m g c s ε hp
  let A := {y : State | Y y ≤ Y π + 1 ∧ ∀ i, |test (g i) y - test (g i) π| < δ}
  have incl : neighborhood g π ε ⊆ Subtype.val '' A := by
    intro ν hν
    obtain ⟨lo,hi⟩ := lt_min_iff.mp (lt_min_iff.mp hν.1).2
    have nz : ν ≠ 0 := by
      intro e
      rw [e,moment_zero,zero_sub,abs_neg,abs_of_pos (yp π)] at lo
      exact lt_irrefl _ lo
    refine ⟨⟨ν,nz⟩,⟨?_,fun i => (lt_min_iff.mp (hν.2 i)).1⟩,rfl⟩
    change moment ν 128 ≤ Y π + 1
    linarith only [(abs_lt.mp hi).2]
  refine ⟨p,hp',fun x hx => ?_⟩
  change ENNReal.ofReal p ≤ transition K k b x A
  rw [transition,Kernel.comapRight_apply,Kernel.comap_apply,Kernel.map_apply _ (focus_meas _ _ _)]
  refine (hit x hx).trans ((measure_mono (preimage_mono incl)).trans ?_)
  apply le_trans (Measure.le_map_apply (focus_meas b k 0).aemeasurable _)
  exact Measure.le_comap_apply Subtype.val _ Subtype.val_injective
    (fun t ht => ((MeasurableEmbedding.subtypeVal nonzero_meas).measurableSet_image.mpr
      ht).nullMeasurableSet) A

/-- A common tolerance is equivalent to a separate positive tolerance
for each of the finitely many tests, including the empty list. -/
theorem access_with_tolerances (h : FixedLevelAccess P) (hL : 0 < L)
    (ne : (box Y Z L).Nonempty) (π : State) :
    ∃ R : ℝ, Y π ≤ R ∧
    ∀ (m : ℕ) (g : Fin m → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (g i)) →
      (∀ i, HasCompactSupport (g i)) → ∀ δ : Fin m → ℝ, (∀ i, 0 < δ i) →
      ∃ p : ℝ, 0 < p ∧ ∀ x ∈ box Y Z L, ENNReal.ofReal p ≤
        P x {y | Y y ≤ R ∧ ∀ i, |test (g i) y - test (g i) π| < δ i} := by
  obtain ⟨R,hR,u⟩ := h L hL ne π
  refine ⟨R,hR,fun m g c s δ hd => ?_⟩
  have e : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, t < δ i :=
    eventually_all.mpr fun i => gt_mem_nhds (hd i)
  obtain ⟨t,tp,td⟩ := (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ ∀ i, t < δ i from
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (e.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨p,hp,a⟩ := u m g c s t tp
  exact ⟨p,hp,fun x hx => (a x hx).trans (measure_mono fun y hy =>
    ⟨hy.1,fun i => (hy.2 i).trans (td i)⟩)⟩

end SHEUnified.EigenBridge
end

/-! The discrete witness at the spectral radius of the genuine physical transition. -/

noncomputable section
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory (Kernel)
open Unified.Local17 Unified.Local17.Physical
open Unified.Theory06
open Unified.Theory06.Vague (Part Test embed Chart)
open SHEUnified.R5B
open scoped Topology ENNReal ContDiff
namespace SHEUnified.EigenBridge
variable {P : Kernel State State} {θ q r M C L : ℝ}

variable {K : Law} {k b : ℝ}

/-- A single F supplies all components, including the full-space Hölder estimate
and the extension to arbitrary locally finite measures in each Y-level. -/
theorem transition_eigenfunction
    (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (hm : 0 < M) (hq : 0 ≤ q)
    (hr : q < radius (transition K k b))
    (off : ∀ x ∉ box Y Z M, act (transition K k b) V x ≤ q * V x)
    (aux : ∀ u ∈ ({1/8,3/8} : Set ℝ), ∀ x ∉ box Y Z M,
      act (transition K k b) (auxWeight Y Z u) x ≤ q * auxWeight Y Z u x)
    (gate : survivalGate K k b)
    (vague : testSmoothing (transition K k b) (1/8)) (access : zoomAccess K k b) :
    let P := transition K k b
    let r := radius P
    ∃ F : State → ℝ,
      discreteLimit K k b r (1/8) F ∧ positiveBoxes (restoreZero 0 F) ∧
      @Measurable State ℝ (borel State) inferInstance F ∧
      (∃ T, 0 ≤ T ∧ spectralHolder (restoreZero 0 F) T (1/8)) ∧
      (∃ G, ExtendsOn charts (restoreZero 0 F) G ∧
          ∀ L : ℝ, let _ := levelMetric L; Continuous (G L)) ∧
      (∀ L : ℝ, 0 < L → (box Y Z L).Nonempty → 0 < sInf (F '' box Y Z L)) ∧
      Tendsto (fun L : ℝ => ⨆ x : {x // x ∉ box Y Z L}, F x.val / V x.val) atTop (𝓝 0) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∀ x,
        Integrable ((act P)^[n] V) (P x) ∧
        (act P)^[n] V x ≤ q ^ n * V x + B * r ^ n * F x := by
  have sm := smoothing_of_gate ⟨hb.1,hb.2.le⟩ law gate
  obtain ⟨l,_,_,tl⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (radius (transition K k b))
  obtain ⟨_,F,_,_,_,lim,pos,mf,_,⟨G,ext⟩,pw⟩ := resolvent_positive_subsequence hb law
    (θ := 1/8) (by constructor <;> norm_num) hm hq hr off aux sm vague access tl
  obtain ⟨_,_,_,⟨T,tp,osc⟩,dec,eig,_⟩ := id lim
  exact ⟨F,lim,pos,mf,⟨T,tp,restore_osc osc⟩,
    ⟨G,ext,extension_all_levels charts_vague ext⟩,fun _ => inf_box (floors_of_boxes pos),
    sup_tail (fun x => (eig x).1) dec,pw⟩

/-- The exact discrete conjunction of Physical.actual_spectral. The
lower radius bound is the input already treated by the hit argument. -/
theorem discrete_spectral_witness
    (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (hm : 0 < M)
    (low : b ^ (1/2:ℝ) ≤ radius (transition K k b))
    (off : ∀ x ∉ box Y Z M, act (transition K k b) V x ≤ b ^ (3/2:ℝ) * V x)
    (aux : ∀ u ∈ ({1/8,3/8} : Set ℝ), ∀ x ∉ box Y Z M,
      act (transition K k b) (auxWeight Y Z u) x ≤ b ^ (3/2:ℝ) * auxWeight Y Z u x)
    (gate : survivalGate K k b)
    (vague : testSmoothing (transition K k b) (1/8)) (access : zoomAccess K k b) :
    let r := radius (transition K k b)
    ∃ F, discreteLimit K k b r (1/8) F ∧ positiveBoxes (restoreZero 0 F) ∧
      @Measurable State ℝ (borel State) inferInstance F ∧
      ∃ T, 0 ≤ T ∧ spectralHolder (restoreZero 0 F) T (1/8) := by
  have gap : b ^ (3/2:ℝ) < radius (transition K k b) :=
    (Real.rpow_lt_rpow_of_exponent_gt hb.1 hb.2 (by norm_num : (1/2:ℝ)<3/2)).trans_le low
  obtain ⟨F,lim,pos,mf,osc,_⟩ := transition_eigenfunction hb law hm
    (Real.rpow_nonneg hb.1.le (3/2:ℝ)) gap off aux gate vague access
  exact ⟨F,lim,pos,mf,osc⟩

end SHEUnified.EigenBridge
end
