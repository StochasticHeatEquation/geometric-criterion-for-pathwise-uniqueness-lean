import Unified.Theory05.WalshIto
import Unified.Theory05.WalshDensity

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

variable [F.IsComplete P]
  {H K : Field Ω}

def ContinuousEnergy (F : Filtration ℝ≥0 m) (P : Measure Ω) : Prop :=
  ∀ {K : Field Ω}, PredictableField F K → LocallySquareIntegrable P K →
    ∀ᵐ ω ∂P, Continuous (fun t => energy K t ω)

variable (reg : ContinuousEnergy F P)

include reg in
/-- The drift is the pathwise space-time pairing, including for random K.
The exceptional set is independent of time. -/
theorem cov_regular (ph : PredictableField F H) (pk : PredictableField F K)
    (lh : LocallySquareIntegrable P H) (lk : LocallySquareIntegrable P K) :
    Adapted F (cov H K) ∧ ∀ᵐ ω ∂P, Continuous (fun t => cov H K t ω) := by
  let J (i : Fin 2) := if i = 0 then H else K
  have p (i) : PredictableField F (J i) := by unfold J; split <;> assumption
  have l (i) : LocallySquareIntegrable P (J i) := by unfold J; split <;> assumption
  let c := fun _ : Fin 2 => (1:ℝ)
  let R (t : ℝ≥0) (ω : Ω) := (energy (mix J c) t ω - energy H t ω - energy K t ω) / 2
  have he : ∀ᵐ ω ∂P, ∀ t, cov H K t ω = R t ω := by
    filter_upwards [energy_gram p l c] with ω h t
    have hh : cov H H t ω = energy H t ω := by rw [energy_eq ph]; simp only [sq,cov]
    have hk : cov K K t ω = energy K t ω := by rw [energy_eq pk]; simp only [sq,cov]
    have hs : cov K H t ω = cov H K t ω := by
      unfold cov
      simp only [mul_comm (readAt K ω _) (readAt H ω _)]
    unfold R
    rw [h t]
    simp [gramPath,Fin.sum_univ_two,c,J,hh,hk,hs]
    ring
  constructor
  · intro t
    have hm : Measurable[F t] (R t) :=
      ((((pred_mix p c).measurable_pathEnergy t).ennreal_toReal.sub
        (ph.measurable_pathEnergy t).ennreal_toReal).sub
        (pk.measurable_pathEnergy t).ennreal_toReal).div_const _
    intro S hS
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hm hS)
    filter_upwards [he] with ω hω
    exact show cov H K t ω ∈ S ↔ _ from by rw [hω t]; rfl
  · filter_upwards [he,reg ph lh,reg pk lk,
      reg (pred_mix p c) (local_mix p l c)] with ω h a b g
    simp_rw [h]
    exact ((g.sub a).sub b).div_const 2

variable [IsProbabilityMeasure P] [F.IsRightContinuous] (W : WhiteNoise P F)


/-- Subtract the drift of the test, in the same space-time normalization.
K already contains the factor 1/(√2 δ) in the short-control application. -/
def shifted (B : Fin d → NoiseSet) (K : Field Ω) (i : Fin d) (t : ℝ≥0) (ω : Ω) :=
  observations W B i t ω - cov (mask (B i)) K t ω

theorem shifted_zero (B : Fin d → NoiseSet) (K : Field Ω) (i : Fin d) :
    shifted W B K i 0 = 0 := by
  have he : observations W B i 0 = 0 :=
    (localIntegral_spec W (mask_pred F (B i)) (mask_local F P (B i))).2.1
  funext ω
  simp [shifted,he,cov,slab]


omit [F.IsComplete P] [F.IsRightContinuous] in
include reg in
theorem mask_continuous (B : Fin d → NoiseSet) (c : Fin d → ℝ) :
    Continuous (quad (clock B) c) := by
  let p := fun i => mask_pred F (B i)
  let l := fun i => mask_local F P (B i)
  obtain ⟨ω,hc,he⟩ := ((reg (pred_mix p c) (local_mix p l c)).and (energy_gram p l c)).exists
  simp_rw [he,gram_mask] at hc
  exact hc

include reg in
theorem shifted_regular (B : Fin d → NoiseSet) (pk : PredictableField F K)
    (lk : LocallySquareIntegrable P K) (D : Ω → ℝ≥0∞) (i : Fin d) :
    Adapted F (shifted W B K i) ∧
      ∀ᵐ ω ∂P.withDensity D, Continuous (fun t => shifted W B K i t ω) := by
  obtain ⟨ha,hc⟩ := cov_regular reg (mask_pred F (B i)) pk (mask_local F P (B i)) lk
  refine ⟨fun t => ((observations_adapted W B i) t).sub (ha t),?_⟩
  apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous P D).ae_le
  filter_upwards [hc] with ω hω
  exact ((localIntegral_spec W (mask_pred F (B i)) (mask_local F P (B i))).1.1 ω).sub hω


include reg in
theorem product_tests (B : Fin d → NoiseSet) (pk : PredictableField F K)
    (lk : LocallySquareIntegrable P K) {D : Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hD : Density D Z F P)
    (hi : ItoRule F (law P D))
    (hw : Products D Z (shifted W B K) B F P) :
    WhiteTests (shifted W B K) B F (law P D) := by
  have hr := shifted_regular reg W B pk lk (fun ω => ENNReal.ofReal (D ω))
  exact from_coordinates hi (hD.coordinates hw) (shifted_zero W B K)
    (fun i => (hr i).1) (fun i => (hr i).2) (mask_continuous reg B)

#print axioms product_tests
end Theory05.Walsh
