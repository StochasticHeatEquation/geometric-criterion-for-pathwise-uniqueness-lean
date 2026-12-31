import TriHeatDiff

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

def patched (D : MarkedPRM δ P F) (k : ℕ) (L : ℕ → ScalarField Ω) :=
  patch (capTime D (active_meas k) (active_bdd k)) L

def Caps (D : MarkedPRM δ P F) (p : RootAux.Admissible δ.val γ)
    (k : ℕ) (ν : FiniteMeasure ℝ) (u : Paths.Field Ω) (L : ℕ → ScalarField Ω) : Prop :=
  ∀ i : ℕ, SignedCap D p k ν u (i+1:ℝ) (L i)

theorem Caps.pre_mark (hs : Caps D p k ν u L) (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u) (S : ℝ≥0) :
    PredictableField F (patched D k L) ∧
      ∀ᵐ ω ∂P, ∀ᵐ z ∂box S univ, ∀ j,
        (z.1 : WithTop ℝ≥0) ≤ capTime D (active_meas k) (active_bdd k) j ω →
        patched D k L z.1 ω z.2 = L j z.1 ω z.2 := by
  obtain ⟨hp,ha⟩ := conditional_patch D (active_meas k) (active_bdd k) S univ L
    (fun i => (hs i S).1) (by
      intro i j hij r _ _
      have hl : (i:ℝ) + 1 ≤ (j:ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
      filter_upwards [cap_equal (by positivity) hl hk hu (hs i) (hs j) r] with ω hw
      filter_upwards [(ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp hw]
        with z hz using fun h1 h2 => hz ⟨h1,h2⟩)
  refine ⟨hp,?_⟩
  filter_upwards [ha] with ω hw
  exact (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
    (hw.mono fun _ he hh => he hh.1 hh.2)

theorem Caps.before (hs : Caps D p k ν u L) (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u) (S : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ j, (S : WithTop ℝ≥0) ≤ capTime D (active_meas k) (active_bdd k) j ω →
      ∀ᵐ z ∂box S univ, L j z.1 ω z.2 = patched D k L z.1 ω z.2 := by
  filter_upwards [(hs.pre_mark hk hu S).2] with ω hw
  intro j hj
  filter_upwards [hw,ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz ht
  exact (hz j ((WithTop.coe_le_coe.mpr ht.1.2).trans hj)).symm

theorem Caps.square (hs : Caps D p k ν u L) (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u) (S : ℝ≥0) :
    Theory10.Square P S univ (patched D k L) := by
  filter_upwards [cover_time D (active_meas k) (active_bdd k) S,hs.before hk hu S,
    ae_all_iff.mpr fun i => (hs i S).2.1] with ω hw he hl
  obtain ⟨i,hi⟩ := hw.exists
  exact (hl i).ae_eq (he i hi.le)

theorem Caps.absent_equal (hs : Caps D p k ν u L) (hk : 0 < k)
    (hu : Paths.PredictableField F.predictable u) (S : ℝ≥0) (i : ℕ) :
    ∀ᵐ ω ∂capMeasure D (upperBand δ S (active_meas k) (active_bdd k)
      (by positivity : 0 < (i:ℝ)+1)), ∀ᵐ z ∂box S univ,
        L i z.1 ω z.2 = patched D k L z.1 ω z.2 := by
  have hm : 0 < (i:ℝ)+1 := by positivity
  let B := upperBand δ S (active_meas k) (active_bdd k) hm
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D B)
  filter_upwards [hac.ae_le (before_first D (active_meas k) (active_bdd k) hm S),
    cap_absent D (active_meas k) (active_bdd k) hm (le_refl S) le_rfl,
    hac.ae_le (hs.before hk hu S)] with ω hw he hb
  exact hb i (hw.mpr he).le

theorem box_slice {Q : Measure Ω} (he : ∀ᵐ ω ∂Q, ∀ᵐ z ∂box S univ, f z.1 ω z.2 = g z.1 ω z.2) :
    EqualOn Q S f g := by
  filter_upwards [he] with ω hw
  rw [← Local20.Cap.map_box]
  apply Local20.Cap.embedding.ae_map_iff.mpr
  filter_upwards [hw] with z hz
  simpa only [slice,Local20.Cap.embed,Prod.map_fst,Prod.map_snd,id_eq,Real.toNNReal_coe] using hz

end SHEUnified.TriHeat
end
