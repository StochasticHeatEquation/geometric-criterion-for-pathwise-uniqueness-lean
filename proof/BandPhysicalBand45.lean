import BandVectorRaw45

/-! Exact vector representation on every deterministic prefix of
L43.Picard.Solves. The mark at S belongs to (0,S], the mark at the
upper cutoff M belongs to (δ,M], and all multiplicities are retained. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {δ M L : ℝ} {A : Heat} {c u : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
    {H : ℝ≥0 → Ω → ℝ → Space} {X : ℝ≥0 → Ω → Space}

def markWeight45 (c u : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (p : Point) : ℝ :=
  p.2.2 * (c p.1 ω p.2.1 * u p.1 ω p.2.1)

def markColumn45 (A : Heat) (S : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (ω : Ω) (p : Point) : Space :=
  markWeight45 c u ω p • A.atom S p.1 p.2.1

include hu in
omit m in
theorem column_eq45 (A : Heat) (S : ℝ≥0) (δ M : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (ω : Ω) (N : Measure Point) :
    jumpVector45 (drive A S c u) ω =ᵐ[N.restrict (Ioc 0 S ×ˢ U ×ˢ Ioc δ M)]
      markColumn45 A S c u ω := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc))] with p hp
  rw [jumpVector45,vecTest,drive,ite_eq_left hp.1.1,smul_smul]
  rfl

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem Solves.physical45 (h : Solves D A T U δ M c u G)
    (hδ : 0 < δ) (hm : δ ≤ M) (hS : S ≤ T) :
    ∀ᵐ ω ∂P, IntegrableOn (markColumn45 A S c u ω)
      (Ioc 0 S ×ˢ U ×ˢ Ioc δ M) (D.N ω) ∧
      ∀ᵐ q ∂Clock.spaceTime S, slice u ω q = G ω q +
        ((∫ p in Ioc 0 S ×ˢ U ×ˢ Ioc δ M, markColumn45 A S c u ω p ∂D.N ω) -
          vectorDrift a S U δ (drive A S c u) ω : Space) q := by
  obtain ⟨X,hX,he⟩ := h.2.2 S hS
  have hp := drive_pred A hc h.1 S
  have hs := drive_mem hu A hc h.1 h.2.1 hS
  filter_upwards [he,vector_mem45 D hu hb hδ M hp hs,
    vector_corrected45 D hu hb hδ hm hp hs hX] with ω hw hi eq
  have e := column_eq45 hu A S δ M c u ω (D.N ω)
  refine ⟨hi.congr e,?_⟩
  rw [← integral_congr_ae e,← eq]
  exact hw

include hu hb hc in
theorem solves_raw_vector45 (hδ : 0 < δ) (hm : δ < M)
    (h : Solves D A T U δ M c u G) (hS : S ≤ T) :
    ∀ᵐ ω ∂P, ∀ᵐ q ∂Clock.spaceTime S, slice u ω q = G ω q +
      ((∫ p in Ioc 0 S ×ˢ U ×ˢ Ioc δ M,
        (p.2.2 * (c p.1 ω p.2.1 * u p.1 ω p.2.1)) • A.atom S p.1 p.2.1 ∂D.N ω) -
        vectorDrift a S U δ (drive A S c u) ω : Space) q :=
  (Solves.physical45 D hu hb hc h hδ hm.le hS).mono fun _ hw => hw.2

end Unified.Theory11.BandClosure
