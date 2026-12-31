import TriHeatMarked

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


/-- A smaller sufficient alternative to full PRM comparison. Only integer
caps are used. Capped retains the drift from all marks above the cap. -/
def BandPositive (D : MarkedPRM δ P F) : Prop :=
  ∀ (k i T : ℕ), 0 < k → 0 < T → ∀ (ν : FiniteMeasure ℝ)
    (c f : ScalarField Ω) (K : ℝ), Multiplier F (active k) c K →
    (∀ t ω y, 0 ≤ c t ω y) →
    Capped D freeHeat T (active k) (i+1:ℝ) c f (sourceHeat Ω ν) →
    ∀ᵐ ω ∂P, ∀ᵐ z ∂box T univ, 0 ≤ f z.1 ω z.2

theorem Caps.nonnegative (hs : Caps D p k ν u L) (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u) (b : BandPositive D) (T : ℕ) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, 0 ≤ slice (patched D k L) ω z := by
  rcases eq_or_ne T 0 with rfl|ht
  · simp [Clock.spaceTime]
  have h (i : ℕ) := b k i T hk (Nat.pos_of_ne_zero ht) ν _ (L i) _
    (ratio_multiplier p hk hu (hs i T).1)
    (fun t ω y => (coeffRatio_spec p hk u (L i) t ω y).1.1) (hs i T)
  filter_upwards [cover_time D (active_meas k) (active_bdd k) T,hs.before hk hu T,
    ae_all_iff.mpr h] with ω hx he hl
  obtain ⟨i,hi⟩ := hx.exists
  rw [← Local20.Cap.map_box]
  apply Local20.Cap.embedding.ae_map_iff.mpr
  filter_upwards [he i hi.le,hl i] with z hz hp
  simpa only [slice,Local20.Cap.embed,Prod.map_fst,Prod.map_snd,id_eq,Real.toNNReal_coe]
    using (hp.trans_eq hz)

theorem Caps.signed (hs : Caps D p k ν u L) (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u) :
    Signed (.marked D) p k ν u (patched D k L) := by
  have hz : ∀ ω y, patched D k L 0 ω y = 0 := by
    intro ω y
    simp [patched,patch,stopField]
  refine ⟨(hs.pre_mark hk hu 0).1,fun T => ?_⟩
  obtain ⟨Y,hY,he⟩ := hs.full_real hk hu T
  refine ⟨Y,?_,?_⟩
  · rw [← input_exact p k u hz]
    exact hY
  filter_upwards [he] with ω hw
  have hx := (Lp.coeFn_add (Conv.init T ν) (Y T ω)).filter_mono (ae_mono (le_plane T))
  filter_upwards [hw,hx,Conv.init_ae T ν] with z e h₁ h₂
  rw [e,U,h₁,Pi.add_apply,h₂]
  rfl


theorem Signed.stage_of_nonnegative (hs : Signed b h k ν u f)
    (hn : ∀ T : ℕ, ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, 0 ≤ slice f ω z) :
    Stage b h k ν u (pos f) := by
  refine ⟨pred_pos hs.pred,fun T => ?_⟩
  obtain ⟨N,j⟩ := hs.solves T
  refine ⟨N,?_,?_⟩
  · have e : Conv.integrand T 1 (amp h k u (pos f)) =
        (fun s ω y => gField h k u f s ω y • Conv.atom T s y) := by
      funext s ω y
      simp [Conv.integrand,gField]
    rw [e]
    exact j.stochastic
  filter_upwards [j.mild,hn T] with ω hw hp
  filter_upwards [hw,hp] with z hz hn'
  exact (Real.coe_toNNReal _ hn').trans hz

theorem marked_stages_from_bands (D : MarkedPRM δ P F) (p : RootAux.Admissible δ.val γ)
    (ν : FiniteMeasure ℝ) (hu : Paths.PredictableField F.predictable u)
    (b : BandPositive D) : ∃ V, Approx (.marked D) p ν u V := by
  choose L hL using fun i j : ℕ =>
    build_cap D p (Nat.succ_pos i) hu ν (by positivity : 0 < (j:ℝ)+1)
  have hs (i : ℕ) : Caps D p (i+1) ν u (L i) := hL i
  exact ⟨fun i => pos (patched D (i+1) (L i)),fun i =>
    ((hs i).signed (Nat.succ_pos _) hu).stage_of_nonnegative
      ((hs i).nonnegative (Nat.succ_pos _) hu b)⟩

end SHEUnified.TriHeat
end
