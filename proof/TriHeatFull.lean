import TriHeatPatch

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

variable {p : RootAux.Admissible δ.val γ} {L : ℕ → ScalarField Ω}
variable {Y : ℝ≥0 → Ω → Conv.Space}

/-- Identification on each no-larger-mark event, allowing the two predictable
multipliers to be different off that event. -/
theorem cap_to_whole (hm : 0 < M) (hk : 0 < k) (hu : Paths.PredictableField F.predictable u)
    (hf : SignedCap D p k ν u M f) (pg : PredictableField F g)
    (sg : Theory10.Square P S univ g)
    (hy : Tail.Jump Conv.basis D (input S (gField p k u g)) 0 S
      (bandSet (active k) (Ioi 0)) Y)
    (he : ∀ᵐ ω ∂capMeasure D (upperBand δ S (active_meas k) (active_bdd k) hm),
      ∀ᵐ z ∂box S univ, f z.1 ω z.2 = g z.1 ω z.2) :
    ∀ᵐ ω ∂capMeasure D (upperBand δ S (active_meas k) (active_bdd k) hm),
      ∀ᵐ z ∂Clock.spaceTime S, slice g ω z = sourceHeat Ω ν ω z + Y S ω z := by
  have hp := (hf S).1
  have hc := ratio_multiplier p hk hu hp
  have hd := ratio_multiplier p hk hu pg
  have h₁ := drive_pred freeHeat hc hp S
  have h₂ := drive_pred freeHeat hd pg S
  have hf₁ := drive_mem (active_meas k) freeHeat hc hp (hf S).2.1 (le_refl S)
  have hf₂ := drive_mem (active_meas k) freeHeat hd pg sg (le_refl S)
  have hs := drive_supp freeHeat hd S g
  obtain ⟨X,hX,hx⟩ := (hf S).2.2 S le_rfl
  rw [ratio_drive p hk u f S] at h₁ hf₁ hX hx
  rw [ratio_drive p hk u g S] at h₂ hf₂ hs
  obtain ⟨K,hK⟩ := Tail.jump_exists Conv.basis D h₂ (band_meas k M)
    (jump_clock (active_meas k) (active_bdd k) δ hs hf₂)
  have hl : box S (active k) ≤ box S univ := Measure.restrict_mono_set _
    (show Ioc 0 S ×ˢ active k ⊆ Ioc 0 S ×ˢ (univ : Set ℝ) from fun _ e => ⟨e.1,trivial⟩)
  have hw := hilbert_terminal D (active_meas k) (active_bdd k) hm Conv.basis le_rfl
    h₁ h₂ hf₁ hf₂ hX hK
    (A:=fun _ => (0 : Conv.Space))
    (X:=fun ω => X S ω - vectorDrift δ S (active k) M (input S (gField p k u f)) ω)
    (Y:=fun ω => K S ω - vectorDrift δ S (active k) M (input S (gField p k u g)) ω)
    (ae_of_all _ fun _ => by rw [zero_add]) (ae_of_all _ fun _ => by rw [zero_add])
    (by
      filter_upwards [he] with ω hw
      filter_upwards [(Measure.absolutelyContinuous_of_le hl).ae_le hw] with z hz
      simp only [vecTest,input,drive,gField_eq,hz])
  have hac := Measure.absolutelyContinuous_of_le_smul
    (cap_le D (upperBand δ S (active_meas k) (active_bdd k) hm))
  have hcorr := vector_corrected D (active_meas k) (active_bdd k) hm Conv.basis h₂ hf₂ hK hy
  filter_upwards [hw,hac.ae_le hx,hac.ae_le hcorr,
    cap_absent D (active_meas k) (active_bdd k) hm (le_refl S) le_rfl,
    box_slice (f:=f) (g:=g) he] with ω hxy hv heq hn ha
  have hz : X S ω - vectorDrift δ S (active k) M (input S (gField p k u f)) ω = Y S ω :=
    hxy.trans (heq S le_rfl hn).symm
  rw [hz] at hv
  exact ha.symm.trans hv

end SHEUnified.TriHeat
end
