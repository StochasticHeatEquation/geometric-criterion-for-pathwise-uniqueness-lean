import DotBias6.LogBounds
import DotBias6.LogSlope
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6.LogGrid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q U b V c : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


open SheTheorem Theory05.Levy
variable {K H J : Theory05.Walsh.Field Ω} {ω : Ω} {T : ℝ≥0}

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  {τ σ : Ω → WithTop ℝ≥0}


open TopologicalSpace

theorem log_until (W : WhiteNoise P F) (p : PredictableField F K)
    (l : LocallySquareIntegrable P K) (j : PredictableField F J)
    (f : LocallySquareIntegrable P J) (hσ : IsStoppingTime F σ)
    (ht : ∀ ω, σ ω ≤ ↑T) (ha : 0 < a)
    (hlow : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, a ≤ 1 + localIntegral W p l r ω)
    (he : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (σ ω).untopA), ∀ᵐ y ∂volume,
      J r.toNNReal ω y = (1 + localIntegral W p l r.toNNReal ω)⁻¹ * K r.toNNReal ω y) :
    ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, log (1 + localIntegral W p l r ω) =
      localIntegral W j f r ω - realEnergy J r ω / 2 := by
  let X := localIntegral W p l
  let U := localIntegral W j f
  obtain ⟨v,g,hv⟩ := sum_integrals W p l j f
  let V := localIntegral W v g
  obtain ⟨ρ,hρ,hx⟩ := local_bounds W p l
  obtain ⟨ρu,hρu,hu⟩ := local_bounds W j f
  obtain ⟨η,hη,hw⟩ := local_bounds W v g
  let R := fun n => min (min (ρ n) (ρu n)) (η n)
  have hR : IsLocalizingSequence F R P := (hρ.min hρu).min hη
  let S := fun n => min (R n) σ
  have hs (n) : IsStoppingTime F (S n) := (hR.isStoppingTime n).min hσ
  have hcσ (ω) : ↑(σ ω).untopA = σ ω := by
    have H := ((ht ω).trans_lt (WithTop.coe_lt_top T)).ne
    generalize σ ω = x at *
    cases x with
    | top => exact (H rfl).elim
    | coe _ => rfl
  have hle (n ω) : S n ω ≤ ↑(σ ω).untopA := by
    rw [hcσ ω]
    exact min_le_right ..
  have hdata (n) : Data F P (stoppedProcess X (S n)) (stoppedProcess (realEnergy K) (S n))
      (stoppedProcess U (S n)) (stoppedProcess (realEnergy J) (S n))
      (stoppedProcess V (S n)) (stoppedProcess (realEnergy (K+J)) (S n)) a n := by
    refine ⟨ha,shorten (hx n) (hs n) (fun ω =>
      (min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..))),
      shorten (hu n) (hs n) (fun ω =>
      (min_le_left ..).trans ((min_le_left ..).trans (min_le_right ..))),
      shorten (hw n) (hs n) (fun ω => (min_le_left ..).trans (min_le_right ..)),
      hv.mono (fun ω H r => H (timeCap (S n ω) r)),?_,?_⟩
    · filter_upwards [hlow] with ω H r
      exact H (timeCap (S n ω) r) (WithTop.coe_le_coe.mp (by
        rw [cap_coe]; exact (min_le_right ..).trans (hle n ω)))
    · filter_upwards [he,l T,f T,g T] with ω H hK hJ hV
      have hT : (σ ω).untopA ≤ T := WithTop.untopA_mono (WithTop.coe_lt_top T).ne (ht ω)
      have hk := ne_top_of_le_ne_top hK (pathEnergy_mono _ _ hT)
      have hj := ne_top_of_le_ne_top hJ (pathEnergy_mono _ _ hT)
      have hm := ne_top_of_le_ne_top hV (pathEnergy_mono _ _ hT)
      refine ⟨(energy_slope p j hk hj (z:=fun r => ((1+X r ω)⁻¹)^2) ?_).clip (hle n ω),
        (energy_slope p v hk hm (z:=fun r => (1+(1+X r ω)⁻¹)^2) ?_).clip (hle n ω)⟩
      · filter_upwards [H] with r Hr
        filter_upwards [Hr] with y Hy
        rw [Hy,mul_pow]
      · filter_upwards [H] with r Hr
        filter_upwards [Hr] with y Hy
        simp only [Pi.add_apply,Hy,X]
        ring
  have hfix (r : ℝ≥0) : ∀ᵐ ω ∂P, 1 + stoppedProcess X σ r ω =
      exp (stoppedProcess U σ r ω - stoppedProcess (realEnergy J) σ r ω / 2) := by
    filter_upwards [hR.tendsto_top,ae_all_iff.mpr (fun n => (hdata n).likelihood r)] with ω H h
    obtain ⟨n,hn⟩ := (H.eventually (lt_mem_nhds (WithTop.coe_lt_top r))).exists
    have hrr : min (↑r : WithTop ℝ≥0) (S n ω) = min (↑r : WithTop ℝ≥0) (σ ω) := by
      rw [show S n ω = min (R n ω) (σ ω) from rfl,← min_assoc,min_eq_left (le_of_lt hn)]
    simpa only [stoppedProcess,hrr] using h n
  filter_upwards [ae_all_iff.mpr fun i => hfix (denseSeq ℝ≥0 i),
    (localIntegral_bracket W j f).2.2.1] with ω h hc r hr
  have hx' := path_stop (X:=X) (ω:=ω) ((localIntegral_spec W p l).1.1 ω) σ
  have hu' := path_stop (X:=U) (ω:=ω) ((localIntegral_spec W j f).1.1 ω) σ
  have hb' := path_stop hc.2.1 σ
  have hr' : (r : WithTop ℝ≥0) ≤ σ ω :=
    (WithTop.coe_le_coe.mpr hr).trans_eq (hcσ ω)
  have heq := congrFun (Continuous.ext_on (denseRange_denseSeq ℝ≥0)
    ((continuous_const (y:=(1:ℝ))).add hx')
    (hu'.sub (hb'.div_const 2)).rexp
    (by rintro _ ⟨i,rfl⟩; exact h i)) r
  change 1 + stoppedProcess X σ r ω =
    exp (stoppedProcess U σ r ω - stoppedProcess (realEnergy J) σ r ω / 2) at heq
  simp only [stoppedProcess_eq_of_le hr'] at heq
  exact (congrArg Real.log heq).trans (Real.log_exp _)

#print axioms log_until
end DotBias6.LogGrid
