import L43.WRun

/-! A previous terminal measure is specified up to a null set.
Such changes of representative do not alter later white paths or readings. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified.DotTakeover Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

open Unified.Conv Unified.Couple.Lip
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory11.White43
open scoped Unified.Conv
variable {ν : Law Ω} {I : ℝ × ℝ} [F.IsComplete P] [F.IsRightContinuous]


open Unified.Theory11.BandClosure
open FiniteTable
variable {l h : ℝ≥0} {n j : ℕ} {B : Inserts F n} {B' : Inserts F j} {φ : ℝ → ℝ}
    {M : ℝ≥0 → Ω → ℝ} {E : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}


variable {O : Option (ℝ × ℝ)} {hO : ValidDomain O}

omit [IsProbabilityMeasure P] in
theorem global_box (h : Picard.Global P T u v) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2 := by
  filter_upwards [h] with ω hw
  rw [← real_time_strip] at hw
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hm := (he.prodMap (MeasurableEmbedding.id (α := ℝ))).ae_map_iff.mp hw
  filter_upwards [hm] with p hp
  simpa [slice] using hp

theorem white_law_unique (pc : PredictableField F c) (hL : 0 ≤ L)
    (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hu : WhiteTable W T hO ξ B c u) (hv : WhiteTable W T hO ν B c v)
    (hx : states W T hO ξ B c u X) (hy : states W T hO ν B c v Y)
    (e : ξ =ᵐ[P] ν) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, onD (spatialDomain O) u p.1 ω p.2 =
      onD (spatialDomain O) v p.1 ω p.2) ∧ ∀ t ≤ T, X t =ᵐ[P] Y t := by
  have hv' : WhiteTable W T hO ξ B c v := by
    refine ⟨hv.1,?_⟩
    intro t ht
    filter_upwards [e,hv.2 t ht] with ω he hw
    filter_upwards [hw] with p hp
    rw [hp,white_start,white_start,he]
  have hy' : states W T hO ξ B c v Y := by
    refine ⟨hy.1,?_⟩
    intro t ht φ hf
    filter_upwards [e,hy.2 t ht φ hf] with ω he hw
    rw [hw]
    simp only [White43.table_read,White43.reading,Pi.add_apply,insertStart,startRead,he]
  have u' : equation W T hO ξ B c u :=
    (physical_iff W (stable_heat_restricts O) (restrict_multiplier O pc hL hc)).mpr hu
  have v' : equation W T hO ξ B c v :=
    (physical_iff W (stable_heat_restricts O) (restrict_multiplier O pc hL hc)).mpr hv'
  exact ⟨global_box (table_unique pc hL hc u' v'),fun _ => unique_states pc hL hc u' v' hx hy'⟩

variable {w w' : ScalarField Ω} {Z Z' : State Ω} {H H' : GlobalLaw Ω}

theorem white_tables_unique (plan : Plan G r T)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (g : Scheduled F P G r T (whiteLaw W c B) H u w ξ X Z)
    (f : Scheduled F P G r T (whiteLaw W c B) H' v w' ν Y Z') (e : ξ =ᵐ[P] ν) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2) ∧
      ∀ t ≤ T, X t =ᵐ[P] Y t := by
  apply scheduled_unique plan g f e
  intro z _ x y b d A A' eq hb hd
  obtain ⟨_,_,h1,h2,rfl⟩ := hb
  obtain ⟨_,_,h3,h4,rfl⟩ := hd
  have p : PredictableField (restart F z.cut) (later z.cut c) :=
    Shift.realField (τ := fun _ => z.cut) (isStoppingTime_const F z.cut) pc
  exact white_law_unique p hL (fun s => hc (z.cut+s)) h1 h3 h2 h4 eq

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.white_tables_unique
