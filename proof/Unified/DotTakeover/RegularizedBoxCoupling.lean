import Unified.DotTakeover.RegularizedBoxCore

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.RegularizedBox
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob G23.JointLaw.Space.complete G23.JointLaw.Space.rc

def zAt (b k : ℝ) (μ : FM) := b^(-k)*HeatStart.evolve μ b 0
def yAt (b k : ℝ) (μ : FM) := b^(-k)*HeatStart.evolve μ (128*b) 0
def boxAt (b k L : ℝ) : Set FM := {μ | L⁻¹ ≤ zAt b k μ ∧ yAt b k μ ≤ L}
def entryAt (b k L ε : ℝ) : Set FM := {μ | L⁻¹ < zAt b k μ ∧ yAt b k μ < L-2*ε}

theorem zoom_Z (μ : FM) {b : ℝ} (hb : 0 < b) (k : ℝ) :
    Z (Unified.Local17.Physical.focus b k 0 μ) = zAt b k μ := by
  have he (ν : FM) : Z ν = Unified.Local17.Physical.moment ν 1 := by
    simp only [Z,Unified.Local17.Physical.moment,HeatStart.evolve,zero_sub,heatKernel_neg]
  rw [he,OrdinaryWindowPower.physical_moment_zoom _ hb zero_lt_one,mul_one]
  rfl

theorem zoom_Y (μ : FM) {b : ℝ} (hb : 0 < b) (k : ℝ) :
    Y (Unified.Local17.Physical.focus b k 0 μ) = yAt b k μ := by
  have he (ν : FM) : Y ν = Unified.Local17.Physical.moment ν 128 := by
    simp only [Y,Unified.Local17.Physical.moment,HeatStart.evolve,zero_sub,heatKernel_neg]
  rw [he,OrdinaryWindowPower.physical_moment_zoom _ hb (by norm_num),mul_comm b 128]
  rfl

theorem box_zoom (b k L : ℝ) (hb : 0 < b) (μ : FM) :
    μ ∈ boxAt b k L ↔ Unified.Local17.Physical.focus b k 0 μ ∈ box L := by
  simp only [boxAt,box,mem_setOf_eq,zoom_Z μ hb,zoom_Y μ hb]

theorem entry_zoom (b k L ε : ℝ) (hb : 0 < b) (μ : FM) :
    μ ∈ entryAt b k L ε ↔ Unified.Local17.Physical.focus b k 0 μ ∈ entry L ε := by
  simp only [entryAt,entry,mem_setOf_eq,zoom_Z μ hb,zoom_Y μ hb]

theorem zAt_cont {b : ℝ} (hb : 0 < b) (k : ℝ) : Continuous (zAt b k) :=
  continuous_const.mul (ClosedWindow.heat_fixed_center b 0 hb)

theorem yAt_cont {b : ℝ} (hb : 0 < b) (k : ℝ) : Continuous (yAt b k) :=
  continuous_const.mul (ClosedWindow.heat_fixed_center (128*b) 0 (by positivity))

theorem boxAt_closed {b : ℝ} (hb : 0 < b) (k L : ℝ) : IsClosed (boxAt b k L) :=
  (isClosed_le continuous_const (zAt_cont hb k)).inter (isClosed_le (yAt_cont hb k) continuous_const)

theorem entryAt_open {b : ℝ} (hb : 0 < b) (k L ε : ℝ) : IsOpen (entryAt b k L ε) :=
  (isOpen_lt continuous_const (zAt_cont hb k)).inter (isOpen_lt (yAt_cont hb k) continuous_const)

theorem physical_event {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} (ad : Adapted F X) (v : ℝ≥0) {A : Set FM}
    (hA : MeasurableSet A) :
    (P.toProbabilityMeasure.map (X v)).toMeasure.real A = P.real {w | X v w ∈ A} := by
  rw [Measure.real,ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure,
    Measure.map_apply ((ad v).mono (F.le v) le_rfl) hA]
  rfl

theorem order_tail_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z Z y Y : Ω → ℝ} {L ε : ℝ} (hε : 0 < ε)
    (my : Measurable y) (mY : Measurable Y) (iy : Integrable y P) (iY : Integrable Y P)
    (oz : ∀ᵐ w ∂P, z w ≤ Z w) (oy : ∀ᵐ w ∂P, y w ≤ Y w) :
    P.real {w | L⁻¹ < z w ∧ y w < L-2*ε} ≤
    P.real {w | L⁻¹ ≤ Z w ∧ Y w ≤ L} +
      ((∫ w, Y w ∂P)-(∫ w, y w ∂P))/(2*ε) := by
  let B := {w | 2*ε < Y w-y w}
  have mB : MeasurableSet B := measurableSet_lt measurable_const (mY.sub my)
  have hSub : ∀ᵐ w ∂P, w ∈ {w | L⁻¹ < z w ∧ y w < L-2*ε} →
      w ∈ {w | L⁻¹ ≤ Z w ∧ Y w ≤ L} ∪ B := by
    filter_upwards [oz,oy] with w hz hy hw
    by_cases h : w ∈ B
    · exact Or.inr h
    exact Or.inl ⟨hw.1.le.trans hz,by have he : Y w-y w ≤ 2*ε := le_of_not_gt h; linarith [hw.2]⟩
  have hprob := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)).trans (measureReal_union_le _ _)
  have iB : Integrable (B.indicator (fun _ => 2*ε)) P := (integrable_const _).indicator mB
  have hB := integral_mono_ae iB (iY.sub iy) (by
    filter_upwards [oy] with w hw
    by_cases hb : w ∈ B
    · rw [indicator_of_mem hb]; exact (show 2*ε < Y w-y w from hb).le
    · rw [indicator_of_notMem hb]; exact sub_nonneg.mpr hw)
  rw [integral_indicator mB,setIntegral_const,smul_eq_mul] at hB
  change P.real B*(2*ε) ≤ ∫ w, Y w-y w ∂P at hB
  rw [integral_sub iY iy] at hB
  exact hprob.trans (add_le_add le_rfl ((le_div_iff₀ (show 0 < 2*ε by positivity)).mpr hB))

theorem yAt_mean {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {dr : ClockRoot.Driver P F a} {scheme : SHEClosed.Conditional.Scheme a}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM} (sol : SchemePath dr scheme γ μ X u)
    {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (k : ℝ) :
    let v := (1-b).toNNReal
    Integrable (fun w => yAt b k (X v w)) P ∧
      (∫ w, yAt b k (X v w) ∂P) = b^(-k)*HeatStart.evolve μ (1+127*b) 0 := by
  intro v
  have hbp : 0 < b := hb.1
  have h128 : 0 < 128*b := by positivity
  obtain ⟨i,h⟩ := OrdinaryWindow.physical_mean sol v h128 0 0
  have i' : Integrable (fun w => HeatStart.evolve (X v w) (128*b) 0) P := by simpa using i
  have hv : (v:ℝ) = 1-b := Real.coe_toNNReal _ (by linarith [hb.2])
  have he : (∫ w, HeatStart.evolve (X v w) (128*b) 0 ∂P) = HeatStart.evolve μ (1+127*b) 0 := by
    simpa [hv,show 1-b+128*b=1+127*b by ring] using h
  refine ⟨i'.const_mul _,?_⟩
  unfold yAt
  rw [integral_const_mul,he]

end Unified.DotTakeover.RegularizedBox
#print axioms Unified.DotTakeover.RegularizedBox.box_zoom
#print axioms Unified.DotTakeover.RegularizedBox.entry_zoom
#print axioms Unified.DotTakeover.RegularizedBox.order_tail_probability
#print axioms Unified.DotTakeover.RegularizedBox.yAt_mean
