import Unified.Theory11.OuterJoint
import Unified.Theory11.SpectralWeights
import Unified.Local17.ManyBoundary

/-! Unconditional single-window estimate for strict-zoom-radius-proof.
The Borel test uses the canonical terminal profile on every path. Only the
transition integral uses the almost sure identification after rescaling. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem ProbabilityTheory
open scoped ENNReal NNReal ENat
open Unified.Local17 Unified.Local17.Physical Unified.Theory14.StrictVisits
namespace Unified.Theory11.SpectralCover

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {p : Measure Ω} {G : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {K : Law} {k b M C D r α : ℝ} {u : Paths.Field Ω}

theorem outer_hit_meas (ad : Adapted G X) (b : ℝ) (n : ℕ) (j : OuterIndex b n) :
    MeasurableSet (cellHit (terminalBoundary X) (outerWindow b n j)) := by
  have hm := many_boundary_borel 1 (W := outerWindow b n j) isOpen_Ioo
  simp only [Nat.cast_one, Set.one_le_encard_iff_nonempty] at hm
  exact (show Measurable (X 1) from ad.measurable) hm

theorem outer_readout (reg : ∀ᵐ ω ∂p, X 1 ω ∈ Shift.regularMeasures)
    (hb : 0 < b) (k : ℝ) (n : ℕ) (j : OuterIndex b n) :
    cellHit (terminalBoundary X) (outerWindow b n j) =ᵐ[p]
      (fun ω => focus (b^n) k (outerCenter b n j) (X 1 ω)) ⁻¹' unitBoundary := by
  filter_upwards [reg] with ω hw
  exact (unitBoundary_iff (pow_pos hb n) k (outerCenter b n j)
    (μ := X 1 ω) hw).symm

theorem outer_start_weight (b : ℝ) (n : ℕ) (j : OuterIndex b n) :
    lateV (Cover11.translated (outerCenter b n j)) ≤ heatKernel 128 0 ^ (1/4 : ℝ) :=
  translated_weight (outerCenter b n j)

theorem outer_cell_hit_bound [IsProbabilityMeasure p] [IsMarkovKernel (K 1)]
    (ad : Adapted G X) (tr : ∀ t, Shift.Transition p G X t (K t))
    (init : ∀ᵐ ω ∂p, X 0 ω = translated 0)
    (reg : ∀ᵐ ω ∂p, X 1 ω ∈ Shift.regularMeasures)
    (hb : b ∈ Ioo (0:ℝ) 1) (sc : scaling K k) (law : ∀ μ, heatRead K b μ)
    (hm : 0 < M) (hc : 0 ≤ C) (hd : 0 ≤ D) (hr : 0 ≤ r)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (hg : ∀ n : ℕ, ∀ μ, (act (transition K k b))^[n] V μ ≤ C * r^n * V μ)
    (upper : ∀ μ, HOne K μ ≤ D * lateV μ) :
    (∀ n j, MeasurableSet (cellHit (terminalBoundary X) (outerWindow b n j))) ∧
    0 ≤ D * C * heatKernel 128 0 ^ (1/4 : ℝ) ∧
    ∀ n j, p.real (cellHit (terminalBoundary X) (outerWindow b n j)) ≤
      D * C * heatKernel 128 0 ^ (1/4 : ℝ) * r^n := by
  refine ⟨outer_hit_meas ad b,
    mul_nonneg (mul_nonneg hd hc) weight_top_pos.le, ?_⟩
  intro n j
  let x := outerCenter b n j
  let F := past G hb.1 hb.2
  have hp : ∀ i, F i = G (1-b^i).toNNReal := fun _ => rfl
  have chain := centered_chain hb sc ad tr hp init x
  have hit : CellBound p F (levels k b X x) n
      (cellHit (terminalBoundary X) (outerWindow b n j)) D := by
    intro A ha
    rw [centered_terminal hb sc ad tr hp unitBoundary_meas n x
        (outer_readout reg hb.1 k n j) ha,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [← ENNReal.ofReal_mul hd]
    have h := ENNReal.ofReal_le_ofReal (upper (levels k b X x n ω))
    rwa [HOne, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  have h := late_miss_bound hb law hm hd off hg chain (Nat.zero_le n) hit
  simp only [lateMiss, Nat.sub_zero, Nat.add_zero, Ico_self, notMem_empty,
    false_implies, implies_true, ofPred_true, univ_inter, pow_zero, mul_one] at h
  have hn := mul_nonneg (mul_nonneg hd hc) (pow_nonneg hr n)
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (mul_nonneg hn (lateV_nonneg _))] at h'
  exact h'.trans ((mul_le_mul_of_nonneg_left (outer_start_weight b n j) hn).trans_eq
    (by ring))

/- Type-check the two inputs at the existing strict-radius interface. -/
example [IsProbabilityMeasure p] [IsMarkovKernel (K 1)]
    (hX : realizedHeat K α (translated 0) p G X u)
    (hb : b ∈ Ioo (0:ℝ) 1) (sc : scaling K k) (law : ∀ μ, heatRead K b μ)
    (hm : 0 < M) (hc : 0 ≤ C) (hd : 0 ≤ D) (hr : r ∈ Icc (Real.sqrt b) 1)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (hg : ∀ n : ℕ, ∀ μ, (act (transition K k b))^[n] V μ ≤ C * r^n * V μ)
    (upper : ∀ μ, HOne K μ ≤ D * lateV μ)
    {H : Set Ω} (pos : 0 < p H)
    (inf : ∀ᵐ ω ∂p, ω ∈ H → (terminalBoundary X ω ∩ Ioo (-2) 2).Infinite) :
    Real.sqrt b < r := by
  have reg : ∀ᵐ ω ∂p, X 1 ω ∈ Shift.regularMeasures := by
    obtain ⟨f,_,hf⟩ := hX.1.fixed 1 one_pos
    filter_upwards [hf] with ω hw
    exact ⟨f ω,hw⟩
  obtain ⟨meas,nn,one⟩ := outer_cell_hit_bound hX.1.adapted hX.2.2.1 hX.1.initial
    reg hb sc law hm hc hd
    ((Real.sqrt_nonneg b).trans hr.1) off hg upper
  exact outer_cells14 hb hr pos inf meas nn one

end Unified.Theory11.SpectralCover

#check Unified.Theory11.SpectralCover.outer_hit_meas
#print axioms Unified.Theory11.SpectralCover.outer_hit_meas
#check Unified.Theory11.SpectralCover.outer_readout
#print axioms Unified.Theory11.SpectralCover.outer_readout
#check Unified.Theory11.SpectralCover.outer_start_weight
#print axioms Unified.Theory11.SpectralCover.outer_start_weight
#check Unified.Theory11.SpectralCover.outer_cell_hit_bound
#print axioms Unified.Theory11.SpectralCover.outer_cell_hit_bound
#check Unified.Local17.Physical.centered_terminal
#print axioms Unified.Local17.Physical.centered_terminal
#check Unified.Local17.Physical.late_miss_bound
#print axioms Unified.Local17.Physical.late_miss_bound
#check Unified.Local17.Physical.terminal_readout
#print axioms Unified.Local17.Physical.terminal_readout
#check Unified.Local17.Physical.many_boundary_borel
#print axioms Unified.Local17.Physical.many_boundary_borel
#check Unified.Local17.Physical.centered_chain
#print axioms Unified.Local17.Physical.centered_chain
#check Unified.Local17.Physical.unitBoundary_iff
#print axioms Unified.Local17.Physical.unitBoundary_iff
