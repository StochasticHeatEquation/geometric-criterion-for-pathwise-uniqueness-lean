import L43.RowSquare

/-! The original a.e. inequalities give L² inequalities, including
the support condition on any killed domain. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.White43
open Unified Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2 Unified.Theory10.Window
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1400000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T t : ℝ≥0}
    {O O' : Option (ℝ × ℝ)} {hO : ValidDomain O} {I : ℝ × ℝ}
    {L M : ℝ} {c b u v : ScalarField Ω} {f g : ℝ → ℝ}
    {ξ ν : Ω → FiniteMeasure ℝ} {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {Z : (ℝ → ℝ) → Ω → ℝ} {σ : Ω → ℝ≥0}
variable [F.IsComplete P] [F.IsRightContinuous]
open scoped AnyRank.Stability
open OrderChain.Rank (H)
open AnyRank.Caps (asRow asRow_meas)
open Unified.DotTakeover.L44 (Emission noneInserted duration)
variable {q r : Emission Ω} {a : Ω → ℝ → H} {y : Ω → Plane → ℝ}

def Dominates (P : Measure Ω) (T : ℝ≥0) (q r : Emission Ω) :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ q (ω,p) ∧ q (ω,p) ≤ r (ω,p)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem rows_order (hq : Density F P T q) (hr : Density F P T r)
    (hs : SquareSource P T q) (hu : SquareSource P T r) (ho : Dominates P T q r) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      0 ≤ rows q ω s ∧ rows q ω s ≤ rows r ω s := by
  filter_upwards [rows_eq hq hs,rows_eq hr hu,ho] with ω h1 h2 h3
  have h := to_plane h3
  rw [Clock.spaceTime] at h
  filter_upwards [h1,h2,Measure.ae_ae_of_ae_prod h] with s ha hb hc
  have e : ∀ᵐ z ∂volume, 0 ≤ rows q ω s z ∧ rows q ω s z ≤ rows r ω s z := by
    filter_upwards [ha,hb,hc] with z h4 h5 h6
    rw [h4,h5]
    exact h6
  exact ⟨(Lp.coeFn_nonneg _).mp (e.mono fun _ h => h.1),
    (Lp.coeFn_le _ _).mp (e.mono fun _ h => h.2)⟩

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem rows_support (hq : Density F P T q) (hs : SquareSource P T q)
    (ho : Carries P T O q) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      Analytic.mask O (rows q ω s) = rows q ω s := by
  filter_upwards [rows_eq hq hs,ho] with ω h1 h3
  have h := to_plane h3
  rw [Clock.spaceTime] at h
  filter_upwards [h1,Measure.ae_ae_of_ae_prod h] with s ha hc
  apply Lp.ext
  apply (Analytic.mask_ae O _).trans
  filter_upwards [ha,hc] with z h4 h6
  by_cases hz : z ∈ spatialDomain O
  · exact indicator_of_mem hz _
  rw [indicator_of_notMem hz,h4]
  exact (h6 hz).symm

theorem version_rows (hq : Density F P T q) (hs : SquareSource P T q) :
    AnyRank.Caps.HasVersion P F T (rows q) :=
  AnyRank.Caps.source_version (joint_rows hq) (known_rows hq) (rows_square hq hs)

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.rows_order
#print axioms Unified.Theory11.White43.version_rows
