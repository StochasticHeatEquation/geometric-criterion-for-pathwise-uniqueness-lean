import TriHeatDrift

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
variable {f g : ScalarField Ω} {S : ℝ≥0} {η : ℝ}

open scoped RealInnerProductSpace
variable {R : ℝ≥0} {W : WhiteNoise P F}

open Unified.Stable Unified.Theory10
variable {δ : Stable.Index} {D : MarkedPRM δ P F} {M : ℝ}
def sourceHeat (Ω : Type*) (ν : FiniteMeasure ℝ) : Ω → ℝ × ℝ → ℝ :=
  fun _ z => HeatStart.evolve ν z.1 z.2

def SignedCap (D : MarkedPRM δ P F) (h : RootAux.Admissible δ.val γ)
    (k : ℕ) (ν : FiniteMeasure ℝ) (u : Paths.Field Ω) (M : ℝ) (f : ScalarField Ω) : Prop :=
  ∀ S, Capped D freeHeat S (active k) M (coeffRatio h k u f) f (sourceHeat Ω ν)

variable {p : RootAux.Admissible δ.val γ} {M' : ℝ}

/-- Conditional comparison on the event excluding marks above the lower cap.
Both solutions have the same signed, bounded difference quotient. -/
theorem cap_equal (hm : 0 < M) (hmm : M ≤ M') (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u) (hf : SignedCap D p k ν u M f)
    (hg : SignedCap D p k ν u M' g) (S : ℝ≥0) :
    ∀ᵐ ω ∂capMeasure D (upperBand δ S (active_meas k) (active_bdd k) hm),
      ∀ᵐ z ∂box S univ, f z.1 ω z.2 = g z.1 ω z.2 := by
  let Q := capMeasure D (upperBand δ S (active_meas k) (active_bdd k) hm)
  let c := divided p k u f g
  have hc := divided_multiplier p hk hu (hf S).1 (hg S).1
  have hx := cap_under D (active_meas k) (active_bdd k) hm freeHeat
    (ratio_multiplier p hk hu (hf S).1) le_rfl (hf S)
  have hy := cap_under D (active_meas k) (active_bdd k) hm freeHeat
    (ratio_multiplier p hk hu (hg S).1) hmm (hg S)
  have hx' : Under D Q freeHeat S c (f-g) 0 := by
    refine ⟨pred_sub hx.1 hy.1,?_,fun R hR => ?_⟩
    · filter_upwards [hx.2.1,hy.2.1] with ω h₁ h₂
      exact h₁.sub h₂
    obtain ⟨X,hX,eX⟩ := hx.2.2 R hR
    obtain ⟨Y,hY,eY⟩ := hy.2.2 R hR
    rw [ratio_drive p hk u f R] at hX
    rw [ratio_drive p hk u g R] at hY
    refine ⟨X-Y,?_,?_⟩
    · rw [show c = divided p k u f g by rfl,divided_drive]
      exact jump_sub hX hY
    filter_upwards [eX,eY] with ω ex ey
    have he := (Lp.coeFn_sub (X R ω) (Y R ω)).filter_mono (ae_mono (LinearInputs16.time_le R))
    filter_upwards [ex,ey,he] with z h₁ h₂ h₃
    change slice f ω z - slice g ω z = 0 + (X R ω - Y R ω : Conv.Space) z
    rw [h₁,h₂,h₃,Pi.sub_apply,zero_add,add_sub_add_left_eq_sub]
  have hy' : Under D Q freeHeat S c (0 : ScalarField Ω) 0 := by
    refine ⟨measurable_const,ae_of_all _ (fun _ => MemLp.zero),fun R hR => ?_⟩
    obtain ⟨X,hX,_⟩ := hx.2.2 R hR
    have hj := jump_sub hX hX
    rw [sub_self,sub_self] at hj
    refine ⟨0,?_,?_⟩
    · have hz : drive freeHeat R c (0 : ScalarField Ω) = 0 := by
        funext t ω y
        simp [drive]
      rwa [hz]
    filter_upwards with ω
    have he := (Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))).filter_mono
      (ae_mono (LinearInputs16.time_le R))
    filter_upwards [he] with z hz
    change (0:ℝ) = 0 + (0 : Conv.Space) z
    rw [hz,Pi.zero_apply,zero_add]
  filter_upwards [agree_under D (active_meas k) (active_bdd k) hm freeHeat hc hx' hy']
    with ω hw
  filter_upwards [hw] with z hz
  exact sub_eq_zero.mp hz

theorem build_cap (D : MarkedPRM δ P F) (p : RootAux.Admissible δ.val γ) (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u) (ν : FiniteMeasure ℝ) (hm : 0 < M) :
    ∃ f, SignedCap D p k ν u M f := by
  obtain ⟨f,hf,_,hf'⟩ := cap_fields D p hk hu hm ν
  refine ⟨f,fun S => ⟨hf,field_square (hf' S).1,fun R _ => ?_⟩⟩
  obtain ⟨N,hN,hv⟩ := (hf' R).2
  rw [ratio_drive p hk u f R]
  have hi := drive_mem (active_meas k) freeHeat (ratio_multiplier p hk hu hf)
    hf (field_square (hf' R).1) (le_refl R)
  rw [ratio_drive p hk u f R] at hi
  refine ⟨N,hN,?_⟩
  filter_upwards [hv,cap_drift δ M (pred_gField p k hu hf)
    (fun _ _ _ => NNReal.coe_nonneg _) (fun t ω y => gField_off p k u f t ω) hi]
    with ω hw hd
  have hsub := (Lp.coeFn_sub (N R ω) (vectorDrift δ R (active k) M
    (input R (gField p k u f)) ω)).filter_mono (ae_mono (LinearInputs16.time_le R))
  filter_upwards [hw,hd,hsub,Conv.init_ae R ν] with z hx he hb ha
  rw [hx,hb,Pi.sub_apply,mildValue,Pi.add_apply,Group16Stop.value,ha,he,sub_eq_add_neg]
  rfl

end SHEUnified.TriHeat
end
