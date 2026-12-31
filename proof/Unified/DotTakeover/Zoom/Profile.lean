import Unified.DotTakeover.Zoom.Clock

open MeasureTheory Set Filter Topology TopologicalSpace SheTheorem Unified
open Unified.Local17.Physical (FM powerIndex)
open Unified.Local16
open Unified.Local16.Strong (Fixed)
open scoped NNReal ENNReal
noncomputable section
namespace Unified.DotTakeover.Zoom

theorem cover {b l : ℝ} (_hb : 0 < b) (hb' : b < 1) (N : ℕ)
    (hl : l ∈ Icc (b^N) (1:ℝ)) : ∃ i ≤ N, b*b^i ≤ l ∧ l ≤ b^i := by
  induction N with
  | zero =>
    rw [pow_zero] at hl
    exact ⟨0,le_rfl,by simpa using hb'.le.trans hl.1,by simpa using hl.2⟩
  | succ n ih =>
    rcases le_total (b^n) l with h|h
    · obtain ⟨i,hi,h'⟩ := ih ⟨h,hl.2⟩
      exact ⟨i,Nat.le_succ_of_le hi,h'⟩
    exact ⟨n,Nat.le_succ _,by simpa only [pow_succ'] using hl.1,h⟩

def comparison (b k : ℝ) := b^(-k)*Real.sqrt (127/(100*b))

theorem comparison_pos {b : ℝ} (hb : 0 < b) (k : ℝ) : 0 < comparison b k := by
  unfold comparison
  positivity

theorem kernel_100_127 {b d l : ℝ} (hb : 0 < b) (hd : 0 < d)
    (lo : b*d ≤ l) (hi : l ≤ d) (y : ℝ) :
    heatKernel (100*l) y ≤ Real.sqrt (127/(100*b)) * heatKernel (127*d) y := by
  have hl := (mul_pos hb hd).trans_le lo
  have hp : 0 < 100*l := by positivity
  have hq : 0 < 127*d := by positivity
  have num : 0 < 2*Real.pi*(127*d) := by positivity
  have den : 0 < 2*Real.pi*(100*l) := by positivity
  have ratio : Real.sqrt (2*Real.pi*(127*d)) / Real.sqrt (2*Real.pi*(100*l)) ≤
      Real.sqrt (127/(100*b)) := by
    rw [← Real.sqrt_div num.le]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ den (by positivity : 0 < 100*b)]
    nlinarith only [mul_le_mul_of_nonneg_left lo Real.pi_pos.le]
  have pref : (Real.sqrt (2*Real.pi*(100*l)))⁻¹ ≤
      Real.sqrt (127/(100*b)) * (Real.sqrt (2*Real.pi*(127*d)))⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (Real.sqrt_pos.mpr num),inv_mul_eq_div]
    exact ratio
  have exponent : -y^2/(2*(100*l)) ≤ -y^2/(2*(127*d)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (sq_nonneg y))
  rw [heatKernel,ite_eq_left hp,heatKernel,ite_eq_left hq,← mul_assoc (Real.sqrt (127/(100*b)))]
  exact mul_le_mul pref (Real.exp_le_exp.mpr exponent) (Real.exp_pos _).le (by positivity)

theorem compare_profile {b d l k : ℝ} (hb : 0 < b) (hd : 0 < d) (hk : 0 ≤ k)
    (lo : b*d ≤ l) (hi : l ≤ d) (x : ℝ) (ν : FM) :
    l^(-k) * HeatStart.evolve ν (100*l) x ≤
      comparison b k * (d^(-k)*HeatStart.evolve ν (127*d) x) := by
  have hl := (mul_pos hb hd).trans_le lo
  have test : HeatStart.evolve ν (100*l) x ≤
      Real.sqrt (127/(100*b))*HeatStart.evolve ν (127*d) x := by
    rw [HeatStart.evolve,HeatStart.evolve,← integral_const_mul]
    exact integral_mono (HeatStart.slice_integrable ν (by positivity) x)
      ((HeatStart.slice_integrable ν (by positivity) x).const_mul _)
      (fun y => kernel_100_127 hb hd lo hi (x-y))
  have pow := Real.rpow_le_rpow_of_nonpos (mul_pos hb hd) lo (neg_nonpos.mpr hk)
  rw [Real.mul_rpow hb.le hd.le] at pow
  refine (mul_le_mul pow test (HeatStart.nonneg _ _ _) (by positivity)).trans_eq ?_
  unfold comparison
  ring

def profile (ν : FM) (k x l : ℝ) := l^(-k) * HeatStart.evolve ν (100*l) x

theorem profile_cont (ν : FM) (k x : ℝ) {h : ℝ} (hh : 0 < h) :
    Continuous (fun l : Icc h (1:ℝ) => profile ν k x l.val) := by
  have p : Continuous (fun l : Icc h (1:ℝ) => l.val ^ (-k)) :=
    continuous_subtypeVal.rpow_const (fun l => Or.inl (hh.trans_le l.property.1).ne')
  apply p.mul
  apply continuous_iff_continuousAt.mpr
  intro l
  have hl := hh.trans_le l.property.1
  exact (HeatStart.joint_continuous ν (by positivity : 0 < 100*l.val) x).comp
    (f:=fun z : Icc h (1:ℝ) => (100*z.val,x)) (by fun_prop)

def supProfile (ν : FM) (h k x : ℝ) :=
  sSup (range fun l : Icc h (1:ℝ) => profile ν k x l.val)

theorem exceeds {h k x A : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (ν : FM) :
    A < supProfile ν h k x ↔ ∃ l ∈ Icc h (1:ℝ), A < profile ν k x l := by
  let : Nonempty ↥(Icc h (1:ℝ)) := ⟨⟨h,le_rfl,hh'⟩⟩
  constructor
  · intro g
    by_contra! bad
    apply g.not_ge
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨l,rfl⟩
    exact bad l.val l.property
  · rintro ⟨l,hl,g⟩
    exact g.trans_le (le_csSup (isCompact_range (profile_cont ν k x hh)).bddAbove
      ⟨⟨l,hl⟩,rfl⟩)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω}

theorem tail_meas (ad : Adapted F X) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (k x A : ℝ)
    (s : ℝ≥0) : MeasurableSet[F s] {z | A < supProfile (X s z) h k x} := by
  let I := Icc h (1:ℝ)
  let : Nonempty ↥I := ⟨⟨h,le_rfl,hh'⟩⟩
  let r := denseSeq I
  have eq : {z | A < supProfile (X s z) h k x} =
      ⋃ n : ℕ, {z | A < profile (X s z) k x (r n).val} := by
    ext z
    rw [mem_ofPred_eq,exceeds hh hh',mem_iUnion]
    constructor
    · rintro ⟨l,hl,gt⟩
      exact (denseRange_denseSeq I).exists_mem_open
        (isOpen_lt (continuous_const (y:=A)) (profile_cont (X s z) k x hh)) ⟨⟨l,hl⟩,gt⟩
    rintro ⟨n,g⟩
    exact ⟨_,(r n).property,g⟩
  rw [eq]
  refine MeasurableSet.iUnion fun n => ?_
  have hp := hh.trans_le (r n).property.1
  let := F s
  exact measurableSet_lt measurable_const (measurable_const.mul
    (Shift.Endpoint.measurable_evolve (ad s) (by positivity : 0 < 100*(r n).val) x))

def initial (X : Paths.Process Ω) (b k s x C : ℝ) (N : ℕ) : Set Ω :=
  {z | ∀ i ≤ N, (b^i)^(-k)*HeatStart.evolve (X s.toNNReal z) (127*b^i+b^N) x ≤ C}

theorem initial_meas (ad : Adapted F X) {b : ℝ} (hb : 0 < b) (k s x C : ℝ) (N : ℕ) :
    MeasurableSet[F s.toNNReal] (initial X b k s x C N) := by
  have eq : initial X b k s x C N = ⋂ i : ℕ, ⋂ (_ : i ≤ N),
      {z | (b^i)^(-k)*HeatStart.evolve (X s.toNNReal z) (127*b^i+b^N) x ≤ C} := by
    ext z
    simp only [initial,mem_ofPred_eq,mem_iInter]
  rw [eq]
  let := F s.toNNReal
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_const.mul (Shift.Endpoint.measurable_evolve
      (ad s.toNNReal) (by positivity : 0 < 127*b^i+b^N) x)) measurable_const

omit m in
theorem profile_miss {b k C A : ℝ} (hb : 0 < b) (hb' : b < 1) (hk : 0 ≤ k)
    (hc : 0 < C) (ha : 2*comparison b k*C ≤ A) (pa : 0 < A)
    (X : Paths.Process Ω) (s x : ℝ) (N : ℕ) :
    initial X b k s x C N ∩ {z | A < supProfile (X (s+b^N).toNNReal z) (b^N) k x} ⊆
      {z | ∃ i ≤ N, z ∈ miss X (b^i) k (s+b^N) x s (s+b^N)
        (A/(2*comparison b k*(1+C)))} := by
  have gp := comparison_pos hb k
  rintro z ⟨m,g⟩
  obtain ⟨l,hl,p⟩ := (exceeds (pow_pos hb N) (pow_le_one₀ hb.le hb'.le) _).mp g
  obtain ⟨i,hi,lo,up⟩ := cover hb hb' N hl
  have h := p.trans_le (compare_profile hb (pow_pos hb i) hk lo up x (X (s+b^N).toNNReal z))
  let Y := read X (b^i) k (s+b^N) x
  have small : Y s z ≤ C := by simpa only [Y,read,add_sub_cancel_left] using m i hi
  have big : A < comparison b k * Y (s+b^N) z := by
    simpa only [Y,read,sub_self,add_zero] using h
  have nonneg : 0 ≤ Y s z := read_nonneg (pow_pos hb i) X _ _ _ _ _
  have h1 : A/(2*comparison b k) < Y (s+b^N) z - Y s z := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [ha,big,mul_le_mul_of_nonneg_left small gp.le]
  refine ⟨i,hi,s+b^N,⟨le_add_of_nonneg_right (by positivity),le_rfl⟩,?_⟩
  rw [show A/(2*comparison b k*(1+C)) = A/(2*comparison b k)/(1+C) by field_simp]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < 1+Y s z) (add_le_add le_rfl small))
    (div_lt_div_of_pos_right (h1.trans_le (le_abs_self _)) (by positivity))

end Unified.DotTakeover.Zoom
