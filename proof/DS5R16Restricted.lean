import DS5R16Reading

/-! The exact dyadic calendar and opening restriction. The zero-at-time-zero
    argument is the one in L56 STV8Survival, specialized to our calendar. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows
set_option maxHeartbeats 2000000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q : ℝ}
    {p : Trial P F q H a K A h} {δ : Ω → State} {J : ℕ}

theorem window_dyadic (t : ℝ≥0) (x K q : ℝ) (J : ℕ) :
    ∀ i ∈ Finset.Icc 1 J, ∀ r ∈ stage J i ((2-t : ℝ≥0) : ℝ),
      window t x K q J (r+t) = {y | |y-x| < K * (s i)^(1/q)} := by
  intro i hi r hr
  ext y
  simp only [window,mem_ofPred_eq,add_tsub_cancel_right]
  refine ⟨fun h => h i hi hr,?_⟩
  intro hy j hj hit
  rw [stage_unique (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hi).1 hit hr]
  exact hy

theorem window_initial (small : s J ≤ 1/8) (hk : 0 < K)
    (t : ℝ≥0) (start : (5:ℝ)/4 ≤ t) (stop : t ≤ 2) (x q : ℝ)
    (ν : Measure ℝ) :
    let R := window t x K q J
    (∫ y, FarPair.survival Wiener coord R t 2 y ∂ν.restrict (R t)) =
      ∫ y, survival coord Wiener J ((2-t : ℝ≥0) : ℝ) K q y ∂centered x ν := by
  let R := window t x K q J
  have sched := calendar_schedule small start hk x q
  have ms : MeasurableSet (R t) := by
    obtain ⟨ρ,hρ,eq⟩ := sched.balls t ⟨le_rfl,stop⟩
    rw [show R t = _ from eq]
    exact measurableSet_lt (show Measurable (fun y : ℝ => |y-x|) by fun_prop) measurable_const
  have van (y : ℝ) (out : y ∉ R t) : FarPair.survival Wiener coord R t 2 y = 0 := by
    have hz : Wiener {z | ∀ v ∈ Icc t 2, y + coord (v-t) z ∈ R v} = 0 := by
      apply measure_mono_null (t:={z | coord 0 z ≠ 0}) _
        (ae_iff.mp Wiener_brownian.eval_zero_ae_eq_zero)
      intro z stay zero
      have init := stay t ⟨le_rfl,stop⟩
      simp [zero,out] at init
    exact (congrArg ENNReal.toReal hz).trans ENNReal.toReal_zero
  refine Eq.trans ?_ (read_centered stop Wiener_brownian J x K q ν)
  rw [← integral_indicator ms]
  apply integral_congr_ae
  filter_upwards with y
  by_cases inside : y ∈ R t
  · exact indicator_of_mem inside _
  exact (indicator_of_notMem inside _).trans (van y inside).symm

theorem initial_restricted (small : s J ≤ 1/8) (hk : 0 < K)
    (ball : ∀ r ∈ Icc p.t 2, p.J r = window p.t p.x K q J r)
    {ν : ℝ≥0 → Ω → State}
    (openState : ∀ᵐ z ∂P.restrict p.cut, (ν p.t z).toMeasure =
      (δ z).toMeasure.restrict (p.J p.t))
    (pair : ∀ᵐ z ∂P, p.X 2 p.t z =
      ∫ y, FarPair.survival Wiener coord p.J p.t 2 y ∂(ν p.t z : Measure ℝ)) :
    DS5.Cut.StartReading p δ coord Wiener J := by
  have same : FarPair.survival Wiener coord p.J p.t 2 =
      FarPair.survival Wiener coord (window p.t p.x K q J) p.t 2 := by
    funext y
    unfold FarPair.survival
    apply congrArg Wiener.real
    ext z
    simp only [mem_ofPred_eq]
    exact forall_congr' fun r => forall_congr' fun hr => by rw [ball r hr]
  filter_upwards [ae_restrict_of_ae pair,openState] with z hz he
  rw [hz,he,ball p.t ⟨le_rfl,p.time⟩,same]
  exact window_initial small hk p.t p.tx.1 p.time p.x q _

#print axioms window_dyadic
#print axioms window_initial
#print axioms initial_restricted
end DS5.RealRows
