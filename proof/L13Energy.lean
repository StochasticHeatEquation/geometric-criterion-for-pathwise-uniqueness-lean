import L13NoisePart
import L13Charge
import L13SqLimit
import L13Continuity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv
namespace AnyRank.Caps
open scoped AnyRank.Stability
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16.Unique
open OrderChain.Analytic (domProof diagonal domination)
open OrderChain.Rank (H)
open AnyRank.Innovations (Solution)
set_option maxHeartbeats 750000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {v v' b : ScalarField Ω} {D E : Domain}
  {L : ℝ} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {hD : ValidDomain D} {hE : ValidDomain E}
  {N : ℕ} {β : Fin N → ℝ≥0 → Ω → ℝ} {e : Fin N → ℝ → ℝ}
  {g k : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H}


variable {B : Brownian P F β} {hs : Smooth e} {he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C}
  {σ : Ω → ℝ≥0} {w w' : ScalarField Ω} {Z : ℝ≥0 → Ω → H}
open OrderChain.Spatial (heat source)
open AnyRank.Refinement (Time Ito innovation)

open OrderChain.Analytic (op op_comp mask time_limit)
open AnyRank.Refinement (Closed Random part part_ae applyTime)
open AnyRank.Innovations (sqnorm)
variable {R : Profile} {W : Driver P F R} {s : ℝ≥0}

variable {u : ℕ → ℝ≥0} {U : Set ℝ} {n : ℕ}
  {c : ℝ≥0 → Fin R.width → Time P}

lemma integrand_limit (R : Profile) (hD : ValidDomain D) (b : ScalarField Ω)
    (X : ℝ≥0 → Ω → H) (i : Fin R.width) (hu : Tendsto u atTop (𝓝 t)) {r : ℝ}
    (hr : r ≠ (t:ℝ)) (ω : Ω) :
    Tendsto (fun n => Innovations.integrand R (domProof D hD) b X 0 (u n) i r ω)
      atTop (𝓝 (Innovations.integrand R (domProof D hD) b X 0 t i r ω)) := by
  by_cases hp : 0 < r
  · have hn := (NNReal.continuous_coe.tendsto t).comp hu
    rcases lt_or_gt_of_ne hr with h|h
    · have h₀ := (Real.toNNReal_lt_iff_lt_coe hp.le).mpr h
      have h₁ := hu.eventually (lt_mem_nhds h₀)
      have hh := time_limit hD
        (OrderChain.Rank.act (fun y => √2 * b r.toNNReal ω y * R.e i y)
          (X r.toNNReal ω)) h₀.le (Or.inl h₀) hu (h₁.mono fun _ h => le_of_lt h)
      rw [Innovations.integrand,ite_eq_left (show r ∈ Ioc ((0:ℝ≥0):ℝ) (t:ℝ) from ⟨hp,h.le⟩)]
      refine hh.congr' ?_
      filter_upwards [h₁] with k hk
      rw [Innovations.integrand,ite_eq_left (show r ∈ Ioc ((0:ℝ≥0):ℝ) (u k:ℝ) from
        ⟨hp,Real.toNNReal_le_iff_le_coe.mp (le_of_lt hk)⟩)]
    rw [Innovations.integrand,ite_eq_right (show r ∉ Ioc ((0:ℝ≥0):ℝ) (t:ℝ) from fun z => h.not_ge z.2)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually (gt_mem_nhds h)] with k hk
    rw [Innovations.integrand,ite_eq_right (show r ∉ Ioc ((0:ℝ≥0):ℝ) (u k:ℝ)
      from fun z => (not_le.mpr hk) z.2)]
  simp [Innovations.integrand,hp]

def EnergyBound (P : Measure Ω) (R : Profile) (hD : ValidDomain D) (T : ℝ≥0)
    (b : ScalarField Ω) (X : ℝ≥0 → Ω → H) (M : ℝ × Ω → ℝ) : Prop :=
  Integrable M (volume.prod P) ∧ ∀ t, t ≤ T → ∀ i : Fin R.width,
    ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ‖Innovations.integrand R (domProof D hD) b X 0 t i r ω‖ ^ 2 ≤ M (r,ω)

theorem stopped_bound (R : Profile) (hD : ValidDomain D) (hb : Multiplier F U b L)
    (hv : PredictableField F v) (hX : represents P T X v)
    (hσ : IsStoppingTime F (liftTime σ)) (h : ∀ ω, liftTime σ ω ≤ energyStop v n ω) :
    ∃ M, EnergyBound P R hD T (stopField (liftTime σ) b) X M := by
  obtain ⟨A,ha,hA⟩ := R.uniform
  let C := √2 * L * A
  have hl := hb.nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  let q := stopField (liftTime σ) v
  let M := fun p => C ^ 2 * (charge q p).toReal
  have hm (p) : 0 ≤ M p := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  refine ⟨M,(charge_finite (P:=P) hv hσ h).const_mul (C^2),?_⟩
  intro t ht i
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hX] with r hr
  by_cases hi : r ∈ Ioc ((0:ℝ≥0):ℝ) (t:ℝ)
  · filter_upwards [hr ⟨hi.1,hi.2.trans (NNReal.coe_le_coe.mpr ht)⟩] with ω hw
    rw [Innovations.integrand,ite_eq_left hi]
    by_cases hs : (r.toNNReal : WithTop ℝ≥0) ≤ liftTime σ ω
    · have hp : 0 < r.toNNReal := Real.toNNReal_pos.mpr hi.1
      have hv' : ⇑(X r.toNNReal ω) =ᵐ[volume] q r.toNNReal ω := by
        filter_upwards [hw] with y hy
        simp only [q,stopField,ite_eq_left (And.intro hp hs),hy]
      let a := fun y => √2 * stopField (liftTime σ) b r.toNNReal ω y * R.e i y
      have ha' : Measurable a := (measurable_const.mul
        (AnyRank.Delayed.coeff (hb.pred.stopField hσ) _ _)).mul (R.meas i)
      have ha'' (y) : |a y| ≤ C := by
        unfold a
        rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (show |stopField (liftTime σ) b r.toNNReal ω y| ≤ L
            from by simpa only [Real.norm_eq_abs] using (multiplier hb hσ).bound r.toNNReal ω y)
            (Real.sqrt_nonneg _)) (hA i y) (abs_nonneg _) (by positivity)
      unfold M
      rw [charge_eq hi.1.le hv',← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((OrderChain.Spatial.heat_contract _ _ _ _).trans
        (AnyRank.Stability.act_norm ha' hC ha'' _)) 2
    simp only [stopField,hs,and_false,if_false,mul_zero,zero_mul,act_zero,map_zero,norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact hm _
  filter_upwards with ω
  rw [Innovations.integrand,ite_eq_right hi,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact hm _

end AnyRank.Caps
#print axioms AnyRank.Caps.stopped_bound
#print axioms AnyRank.Caps.integrand_limit
