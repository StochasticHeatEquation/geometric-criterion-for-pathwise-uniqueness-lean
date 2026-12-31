import Unified.LinearInputs16.MarkScalarStop
import Unified.TailLift
import Unified.TailStableFinite

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.MarkScalarActual
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop Unified.Stable
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {a : Stable.Index} {S : Set Point} {V : Set ℝ}
    {f : ScalarField Ω}

lemma norm_div_square (x l : ℝ) (hl : 0 < l) :
    ‖x / l‖ₑ ^ 2 = ‖x‖ₑ ^ 2 / ENNReal.ofReal (l^2) := by
  rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hl, ENNReal.ofReal_div_of_pos hl]
  simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_pow hl.le]

lemma clock_square_eq (hp : PredictableField F f) (ω : Ω) :
    Tail.clock 2 0 T f ω =
      ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T := by
  rw [Tail.prod_clock (show Tail.Pred F f from hp)]
  simp only [Clock.spaceTime, NNReal.coe_zero, ENNReal.rpow_ofNat, slice]

lemma spent_mark_square (hp : PredictableField F f) (hv : MeasurableSet V)
    (hv2 : variance a V ≠ ∞)
    (hSV : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V)
    (ω : Ω) (t : ℝ≥0) (l : ℝ) (hl : 0 < l) :
    spent a (fun z => source S T f z / l) ω t ≤
      variance a V * (Tail.clock 2 0 T f ω / ENNReal.ofReal (l^2)) := by
  have hdiv : ∀ z, source S T (fun s w y => f s w y / l) z = source S T f z / l := by
    intro z
    by_cases hz : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) T
    · simp [source, markedSlice, hz] <;> ring
    · simp [source, markedSlice, hz]
  let g : ScalarField Ω := fun s w y => f s w y / l
  have hg : PredictableField F g := hp.div measurable_const
  unfold spent
  refine (lintegral_mono' Measure.restrict_le_self (fun p => min_le_left _ _)).trans ?_
  rw [show (fun p => ‖source S T f (ω,p) / l‖ₑ ^ 2) =
    (fun p => ‖source S T g (ω,p)‖ₑ ^ 2) from funext fun p => by rw [hdiv]]
  refine (source_square_bound hg hv hv2 hSV ω).trans_eq ?_
  have hL : ENNReal.ofReal (l^2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have he (p : Plane) : ‖slice g ω p‖ₑ ^ 2 =
      (ENNReal.ofReal (l^2))⁻¹ * ‖slice f ω p‖ₑ ^ 2 := by
    change ‖slice f ω p / l‖ₑ ^ 2 = _
    rw [norm_div_square _ _ hl, div_eq_mul_inv, mul_comm]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hL), clock_square_eq hp ω,
    div_eq_mul_inv, mul_comm (ENNReal.ofReal (l^2))⁻¹]

variable {ι : Type*} [Fintype ι] {N : MarkedPRM a P F}

set_option maxHeartbeats 1200000 in
/-- A finite-rank maximal bound for the actual compensated finite-mark
coordinates. The pathwise clock is quadratic, never the α clock. -/
theorem finite_mark_tail (f : ι → ScalarField Ω) (I : ι → ℝ≥0 → Ω → ℝ)
    (hp : ∀ i, PredictableField F (f i))
    (hi : ∀ i, Compensated N (source S T (f i)) (I i))
    (hv : MeasurableSet V) (hv2 : variance a V ≠ ∞)
    (hSV : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V)
    (t : ℝ≥0) {l : ℝ} (hl : 0 < l) :
    P {ω | ∃ s ≤ t, l^2 < ∑ i, (I i s ω)^2} ≤
      (400 * max 1 (variance a V)) *
        ∫⁻ ω, min 1 (Tail.clock 2 0 T
            (fun s w y => Real.sqrt (∑ i, (f i s w y)^2)) ω /
              ENNReal.ofReal ((l/2)^2)) ∂P := by
  classical
  let K : ScalarField Ω := fun s w y => Real.sqrt (∑ i, (f i s w y)^2)
  have hk : PredictableField F K := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact (Finset.measurable_fun_sum Finset.univ fun i _ => (hp i).pow_const 2).sqrt
  have hz (i) (z : Ω × Point) (ht : z.2.1 ≤ (0:ℝ≥0)) : source S T (f i) z = 0 :=
    by
      have h : z.2 ∉ S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) T := fun h => ht.not_gt h.2.1
      simp [source, markedSlice, h]
  have hb := tail_proj_sum hi (G := univ) (MeasurableSet.univ : MeasurableSet[F 0] univ)
    hz t (half_pos hl)
  simp_rw [source, slice_norm] at hb
  simp only [univ_inter, Measure.restrict_univ] at hb
  have hbase := sign_events (P := P) (G := univ) I t hl
  simp only [univ_inter] at hbase
  refine hbase.trans ((ENNReal.div_le_iff (by positivity)
      (ENNReal.natCast_ne_top _)).mpr ((mul_le_mul_right hb 16).trans ?_))
  let A := fun ω => Tail.clock 2 0 T K ω / ENNReal.ofReal ((l/2)^2)
  have he : (∫⁻ ω, min 1 (spent a (fun z => source S T K z / (l/2)) ω t) ∂P) ≤
      max 1 (variance a V) * ∫⁻ ω, min 1 (A ω) ∂P := by
    rw [← lintegral_const_mul' _ _ (max_lt ENNReal.one_lt_top
      (lt_top_iff_ne_top.mpr hv2)).ne]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [mul_min_of_nonneg _ _ zero_le, mul_one]
    apply le_min
    · exact (min_le_left ..).trans (le_max_left ..)
    · exact (min_le_right ..).trans ((spent_mark_square hk hv hv2 hSV ω t
          (l/2) (half_pos hl)).trans (mul_le_mul_left (le_max_right ..) _))
  have hE : (∫⁻ ω, min 1 (spent a (fun z =>
      markedSlice (fun w s y => Real.sqrt (∑ i, (f i s w y)^2)) 0 T S z / (l/2)) ω t) ∂P) ≤
      max 1 (variance a V) * ∫⁻ ω, min 1 (A ω) ∂P := he
  calc
    _ ≤ 16 * ((Fintype.card (ι → Bool) : ℝ≥0∞) * 25 *
        (max 1 (variance a V) * ∫⁻ ω, min 1 (A ω) ∂P)) := by gcongr
    _ = _ := by unfold A K; ring

end Unified.LinearInputs16.MarkScalarActual

#print axioms Unified.LinearInputs16.MarkScalarActual.norm_div_square
#print axioms Unified.LinearInputs16.MarkScalarActual.clock_square_eq
#print axioms Unified.LinearInputs16.MarkScalarActual.spent_mark_square
#print axioms Unified.LinearInputs16.MarkScalarActual.finite_mark_tail
