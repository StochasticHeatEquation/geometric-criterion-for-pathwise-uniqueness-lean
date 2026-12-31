import DotBias6.FeeSign

open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}


def tiltB (R : Ω → ℝ≥0 → ℝ → ℝ) (z : Ω × Point) :=
  R z.1 z.2.1 z.2.2.1 * max z.2.2.2 0

def riskQ (a : Index) (R : Ω → ℝ≥0 → ℝ → ℝ) (g : Ω × Point → ℝ) (l : ℝ)
    (ω : Ω) := ∫⁻ p, ENNReal.ofReal (fee (|g (ω,p)|/l) (tiltB R (ω,p))) ∂intensity a

theorem riskQ_meas (a : Index) (h : MarkedPredictable F g)
    (hR : MarkedPredictable F (tiltB R)) (l : ℝ) :
    Measurable (riskQ a R g l) := by
  have hm := h.measurable.norm.div_const l
  exact ((hm.add hR.measurable).mul (hm.min measurable_const)).ennreal_ofReal.lintegral_prod_right'

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {D : MarkedPRM a P F}

/-- Scalar estimate under the changed compensator, retaining the
original-law compensation on the left. -/
def ScalarTail (D : MarkedPRM a P F) (Q : Measure Ω) (R : Ω → ℝ≥0 → ℝ → ℝ)
    (T : ℝ≥0) : Prop :=
  ∀ {g I}, Compensated D g I → ∀ {r v : ℝ≥0}, r ≤ v → v ≤ T →
    (∀ z, z.2.1 ≤ r → g z = 0) → ∀ {l : ℝ}, 0 < l →
    ∀ {G : Set Ω}, MeasurableSet[F r] G →
    Q (G ∩ {ω | ∃ t ≤ v, l < |I t ω|}) ≤
      400 * ∫⁻ ω in G, riskQ a R g l ω ∂Q

variable {ι : Type*} [Fintype ι]

theorem sign_tail (hR : MarkedPredictable F (tiltB R))
    (hn : ∀ z, 0 ≤ tiltB R z) (ht : ScalarTail D Q R T)
    (hr : r ≤ v) (hv : v ≤ T) {f : ι → Ω × Point → ℝ} {J : ι → ℝ≥0 → Ω → ℝ}
    (hi : ∀ i, Compensated D (f i) (J i)) (hz : ∀ i z, z.2.1 ≤ r → f i z = 0)
    (hl : 0 < l) (hG : MeasurableSet[F r] G) :
    Q (G ∩ {ω | ∃ t ≤ v, l^2 < ∑ i, (J i t ω)^2}) ≤
      25600 * ∫⁻ ω in G, riskQ a R (fun z => Real.sqrt (∑ i, (f i z)^2)) l ω ∂Q := by
  let g := fun (ε : ι → Bool) (z : Ω × Point) => proj ε (fun i => f i z)
  have hp (ε) : MarkedPredictable F (g ε) := (compensated_proj hi ε).predictable
  have he (ε) : Q (G ∩ {ω | ∃ t ≤ v, l/2 < |proj ε (fun i => J i t ω)|}) ≤
      400 * ∫⁻ ω in G, riskQ a R (g ε) (l/2) ω ∂Q := by
    apply ht (compensated_proj hi ε) hr hv _ (half_pos hl) hG
    intro z h
    simp [proj,hz _ z h]
  refine (sign_events J v hl).trans ((ENNReal.div_le_iff (by positivity)
    (ENNReal.natCast_ne_top _)).mpr ((mul_le_mul_right
      (Finset.sum_le_sum (fun ε _ => he ε)) 16).trans ?_))
  let N : ℝ≥0∞ := Fintype.card (ι → Bool)
  have hN : N ≠ ∞ := ENNReal.natCast_ne_top _
  rw [← Finset.mul_sum, ← lintegral_finsetSum _ (fun ε _ => riskQ_meas a (hp ε) hR (l/2))]
  suffices hc : (∫⁻ ω in G, ∑ ε, riskQ a R (g ε) (l/2) ω ∂Q) ≤
      (N*4) * ∫⁻ ω in G, riskQ a R (fun z => Real.sqrt (∑ i, (f i z)^2)) l ω ∂Q from
    (mul_le_mul_right (mul_le_mul_right hc 400) 16).trans_eq (by unfold N; ring)
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hN (by norm_num))]
  apply lintegral_mono
  intro ω
  have hm (ε) : Measurable (fun p => ENNReal.ofReal
      (fee (|g ε (ω,p)|/(l/2)) (tiltB R (ω,p)))) := by
    have hu := ((hp ε).measurable.norm.div_const (l/2))
    exact ((hu.add hR.measurable).mul (hu.min measurable_const)).ennreal_ofReal.comp
      measurable_prodMk_left
  dsimp only [riskQ]
  rw [← lintegral_finsetSum _ (fun ε _ => hm ε),
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hN (by norm_num))]
  apply lintegral_mono
  intro p
  refine (fee_sign (fun i => f i (ω,p)) (half_pos hl) (hn (ω,p))).trans ?_
  dsimp only
  rw [mul_assoc,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_right
  rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), show Real.sqrt (∑ i, f i (ω,p)^2)/(l/2) =
      2*(Real.sqrt (∑ i, f i (ω,p)^2)/l) by ring]
  exact ENNReal.ofReal_le_ofReal (fee_double (by positivity) (hn _))

#print axioms riskQ_meas
#print axioms sign_tail
end DotBias6
