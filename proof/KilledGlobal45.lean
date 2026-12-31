import KilledStage45

/-! Joint white output on the actual unprojected noise. The energy of
the killed field follows from its order before any moment is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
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


omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem white_square45 (h : Group16Stop.FieldL2 P F T v) : Square P T univ v := by
  filter_upwards [h.mem] with ω hw
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  rw [← real_time_strip T,
    (he.prodMap (MeasurableEmbedding.id (α := ℝ))).memLp_map_measure_iff] at hw
  change MemLp (fun p : ℝ≥0 × ℝ => v p.1 ω p.2) 2 (box T univ)
  simpa [Function.comp_def,slice] using hw

theorem white_free_mass45 (pc : PredictableField F c) (hL : 0 ≤ L)
    (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hy : states W T valid_line45 ν (noneInserted F) c v Y)
    (hv : Group16Stop.FieldL2 P F T v) :
    FreeMass45 P (WhiteRead45 W) T c v ν Y := by
  intro t ht
  obtain ⟨J,hj,he⟩ := hy.formulas pc hL hc hv ht (f := fun _ => 1)
    ⟨measurable_const,1,by simp⟩
  have e (s) (hs : s ≤ t) (x) := heat_one45 hs x
  have eq : onD (spatialDomain none) v = v := by
    funext s ω y
    simp [onD,spatialDomain]
  change WhiteRead45 W (integrand45 t c (onD (spatialDomain none) v)
    (heatTest t (fun _ => 1))) J at hj
  rw [eq,freeTest_eq45 e] at hj
  refine ⟨J,hj,?_⟩
  filter_upwards [he] with ω hw
  simpa [insertStart,impulseRead,Finset.univ_eq_empty,stableTest,startRead,massRead,
    evaluate,pair,e 0 bot_le,mass_eq45,RegularizedBounds.mass] using hw

theorem white_joint45 (hp : Plan G r T) (hx : Measurable[F 0] ξ)
    (h0 : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0:ℝ≥0),x) ∈ G)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hy : states W T valid_line45 ν (noneInserted F) c v Y)
    (hv : Group16Stop.FieldL2 P F T v)
    (inputs : ∀ z ∈ r, WhiteInput45 W z c v Y) :
    ∃ u X, WhiteRun45 W G r T c u v ξ X Y ∧ Square P T univ u ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P 2 T c v →
        ∃ A J, Checked45 P F (WhiteRead45 W) G r T c u ξ X A ∧
          Domination45 P F (WhiteRead45 W) T c v ν X Y J) := by
  have hν := opening hy pc hL hc hv (ae_of_all _ fun _ => ae_of_all _ fun _ => trivial)
    (ae_of_all _ fun _ i => Fin.elim0 i)
  have hν0 : under P ξ (Y 0) := by
    filter_upwards [h0,hν] with ω hw he
    rw [he]
    simpa [openingMass,impulseAt,Finset.univ_eq_empty] using hw
  obtain ⟨u,X,g⟩ := white_from_stages45 hp hx hy.1 hν0 hs pc hL hc inputs
  refine ⟨u,X,g,g.square (white_square45 hv),?_⟩
  intro hi hr
  obtain ⟨A,hA⟩ := g.checked hp pc hi hr
  obtain ⟨J,hJ⟩ := white_dom45 (white_free_mass45 pc hL hc hy hv)
    hA.regular g.measures g.fields hr
  exact ⟨A,J,hA,hJ⟩

end Unified.DotTakeover.L44
