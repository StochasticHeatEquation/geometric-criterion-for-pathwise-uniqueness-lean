import L44.Entry
import L43.Orig

/-! The field equation alone needs no finite comparison. Build it on
the given filtered space, with uniqueness at every deterministic prefix
and equality of the predictable values at the actual PRM atoms. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}
    {K H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}


open Unified.Theory11.BandClosure

omit [IsProbabilityMeasure P] in
theorem zero_left (I : ℝ × ℝ) (hy : Measurable[F 0] ν) (hr : Density F P T r)
    (hr2 : ∀ᵐ ω ∂P, MemLp (fun p => r (ω,p)) 2 (box T univ))
    (hr0 : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ r (ω,p)) :
    PairData F P I T 0 ν 0 r := by
  refine ⟨measurable_const,hy,?_,?_,⟨measurable_const,fun _ _ _ => measurable_const,
    ae_of_all _ fun _ => integrable_zero _ _ _⟩,hr,ae_of_all _ fun _ => MemLp.zero,hr2,?_⟩
  · filter_upwards with ω
    simp
    exact bot_le
  · simp
  exact hr0.mono fun _ hw => hw.mono fun _ h => ⟨le_rfl,h,fun _ => rfl⟩

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem density_field (O : Option (ℝ × ℝ))
    (hx : Measurable[F 0] ξ) (hq : Density F P T q)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, x ∈ spatialDomain O)
    (hsq : ∀ᵐ ω ∂P, MemLp (fun p => q (ω,p)) 2 (box T univ))
    (hpos : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ q (ω,p) ∧ (p.2 ∉ spatialDomain O → q (ω,p) = 0)) :
    let G := givenField O ξ (originalSources (.density .empty q hq))
    ∃ H, Chain D (stableHeat O) T U c G H ∧
      BandLimits D (stableHeat O) T U c G H ∧
      Built D hu hb (stableHeat O) T c G H := by
  dsimp only
  rw [original_sources_field]
  have b : Nonempty (Budgets F P T (stableInput ξ (.density .empty q hq) O)) := by
    cases O with
    | none =>
      have d := zero_left (0,1) hx hq hsq (hpos.mono fun _ h => h.mono fun _ e => e.1)
      exact (budgets d (bounded_flows _ _)).2
    | some I =>
      have d : PairData F P I T ξ ξ q q :=
        ⟨hx,hx,ae_of_all _ fun _ => le_rfl,hs,hq,hq,hsq,hsq,
          hpos.mono fun _ h => h.mono fun _ e => ⟨e.1,le_rfl,e.2⟩⟩
      exact (budgets d (bounded_flows _ _)).1
  obtain ⟨B⟩ := b
  obtain ⟨H,hH⟩ := built_of_budgets D hu hb (stableHeat O) hc B (stable_heat_restricts O)
  have h : BandLimits D (stableHeat O) T U c (stableInput ξ (.density .empty q hq) O) H :=
    fun i ε he g hg => (hH.1 i).2.2 ε g he.1 (fun j => (he.2.1 j).le) he.2.2 hg
  have s : Solvable D (stableHeat O) T U c (stableInput ξ (.density .empty q hq) O) :=
    fun _ _ hd hm => glue D hu hb (hd.trans hm) (stableHeat O) hc B (stable_heat_restricts O) hd.le
  exact ⟨H,chain_of_limits D s (fun i => (hH.1 i).1) h,h,hH⟩

include hu hb in
theorem original_density_field (O : Option (ℝ × ℝ))
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hx : Measurable[F 0] ξ) (hq : Density F P T q)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, x ∈ spatialDomain O)
    (hsq : ∀ᵐ ω ∂P, MemLp (fun p => q (ω,p)) 2 (box T univ))
    (hpos : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ q (ω,p) ∧ (p.2 ∉ spatialDomain O → q (ω,p) = 0)) :
    ∃ u, OriginalField D O T c u (givenField O ξ (originalSources (.density .empty q hq))) := by
  obtain ⟨d,hd,_,_,he,_⟩ := nonnegative_driver_version D hu pc hL hbound
  obtain ⟨H,_,_,built⟩ := density_field D hu hb hd O hx hq hs hsq hpos
  exact ⟨_,original_field D hu hb O pc hd he built.2.1⟩

end Unified.DotTakeover.L44
