import TriHeatFull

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

theorem Caps.full_real (hs : Caps D p k ν u L) (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u) (S : ℝ≥0) :
    ∃ Y, Tail.Jump Conv.basis D (input S (gField p k u (patched D k L))) 0 S univ Y ∧
      ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime S, slice (patched D k L) ω z =
        sourceHeat Ω ν ω z + Y S ω z := by
  let w := patched D k L
  have hp : PredictableField F w := (hs.pre_mark hk hu S).1
  have hf : Theory10.Square P S univ w := hs.square hk hu S
  have hc := ratio_multiplier p hk hu hp
  have h₁ := drive_pred freeHeat hc hp S
  have hf₁ := drive_mem (active_meas k) freeHeat hc hp hf (le_refl S)
  have hw := drive_supp freeHeat hc S w
  rw [ratio_drive p hk u w S] at h₁ hf₁ hw
  obtain ⟨Y,hY⟩ := Tail.jump_exists Conv.basis D h₁
    (show MeasurableSet (bandSet (active k) (Ioi 0)) from
      measurable_snd ((active_meas k).prod measurableSet_Ioi))
    (jump_clock (active_meas k) (active_bdd k) δ hw hf₁)
  refine ⟨Y,band_univ D hw hY,?_⟩
  have aux (i : ℕ) : ∀ᵐ ω ∂P,
      (S : WithTop ℝ≥0) < capTime D (active_meas k) (active_bdd k) i ω →
      ∀ᵐ z ∂Clock.spaceTime S, slice w ω z = sourceHeat Ω ν ω z + Y S ω z := by
    have hm : 0 < (i:ℝ) + 1 := by positivity
    let B := upperBand δ S (active_meas k) (active_bdd k) hm
    have back : P.restrict (absent D B) ≪ capMeasure D B :=
      Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
    have he := cap_to_whole hm hk hu (hs i) hp hf hY (hs.absent_equal hk hu S i)
    filter_upwards [(ae_restrict_iff' (absent_meas D B)).mp (back.ae_le he)] with ω hω
    exact fun ht => hω (no_mark_of_lt D (active_meas k) (active_bdd k) hm ht)
  filter_upwards [cover_time D (active_meas k) (active_bdd k) S,
    ae_all_iff.mpr aux] with ω hω he
  obtain ⟨i,hi⟩ := hω.exists
  exact he i hi

theorem marked_signed (D : MarkedPRM δ P F) (p : RootAux.Admissible δ.val γ) (hk : 0 < k)
    (ν : FiniteMeasure ℝ) (hu : Paths.PredictableField F.predictable u) :
    ∃ f, Signed (.marked D) p k ν u f := by
  choose L hL using fun i : ℕ => build_cap D p hk hu ν (by positivity : 0 < (i:ℝ)+1)
  have hs : Caps D p k ν u L := hL
  have hz : ∀ ω y, patched D k L 0 ω y = 0 := by
    intro ω y
    simp [patched,patch,stopField]
  refine ⟨patched D k L,(hs.pre_mark hk hu 0).1,fun T => ?_⟩
  obtain ⟨Y,hY,he⟩ := hs.full_real hk hu T
  refine ⟨Y,?_,?_⟩
  · rw [← input_exact p k u hz]
    exact hY
  filter_upwards [he] with ω hw
  have hx := (Lp.coeFn_add (Conv.init T ν) (Y T ω)).filter_mono (ae_mono (le_plane T))
  filter_upwards [hw,hx,Conv.init_ae T ν] with z e h₁ h₂
  rw [e,U,h₁,Pi.add_apply,h₂]
  rfl

theorem marked_stages (D : MarkedPRM δ P F) (p : RootAux.Admissible δ.val γ)
    (ν : FiniteMeasure ℝ) (hu : Paths.PredictableField F.predictable u)
    (cmp : LinearPositive (.marked D)) : ∃ V, Approx (.marked D) p ν u V :=
  all_stages hu cmp (fun _ hk => marked_signed D p hk ν hu)

end SHEUnified.TriHeat
end
