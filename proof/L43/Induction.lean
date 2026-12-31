import L43.Defect

/-! Simultaneous induction over the physical finite band. Only deterministic
prefixes are used as input. No sampling of a deterministic-time exceptional
set at a random time is needed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open SHEUnified.R2 Unified.Theory07.Killing
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {δ M : ℝ} {u v c f : ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (hc : Multiplier F U c L)

variable [F.IsRightContinuous]
include hu hb in
theorem first_defect (hd : 0 < δ) (hf : PredictableField F f)
    (step : ∀ S ≤ T, ∀ᵐ ω ∂P, samples (D.N ω) S U δ M (fun s y => f s ω y = 0) →
       ∀ᵐ p ∂box S univ, f p.1 ω p.2 = 0) :
    ∀ᵐ ω ∂P, samples (D.N ω) T U δ M (fun s y => f s ω y = 0) ∧
       ∀ᵐ p ∂box T univ, f p.1 ω p.2 = 0 := by
  let d := denseSeq ℝ≥0
  have hall (n : ℕ) : ∀ᵐ ω ∂P, d n ≤ T →
      samples (D.N ω) (d n) U δ M (fun s y => f s ω y = 0) →
        ∀ᵐ p ∂box (d n) univ, f p.1 ω p.2 = 0 := by
    by_cases h : d n ≤ T
    · exact (step _ h).mono fun _ g _ => g
    exact ae_of_all _ fun _ h' => (h h').elim
  filter_upwards [active_finite D hu hb hd M T,zero_until_energy D hf T,
    ae_all_iff.mpr hall,step T le_rfl] with ω fin hz hq hlast
  suffices h : samples (D.N ω) T U δ M (fun s y => f s ω y = 0) from ⟨h,hlast h⟩
  intro x hx hm
  by_contra bad
  let B := {p ∈ active T U δ M | D.N ω {p} ≠ 0 ∧ f p.1 ω p.2.1 ≠ 0}
  have hb' : B.Finite := fin.subset fun _ h => ⟨h.1,h.2.1⟩
  obtain ⟨p,hpm,hmin'⟩ := hb'.toFinset.exists_min_image Prod.fst
    ⟨x,hb'.mem_toFinset.mpr ⟨hx,hm,bad⟩⟩
  have hp : p ∈ B := hb'.mem_toFinset.mp hpm
  have hmin (q : Point) (hq : q ∈ B) : p.1 ≤ q.1 :=
    hmin' q (hb'.mem_toFinset.mpr hq)
  apply hp.2.2
  apply hz p hp.2.1 hp.1.1
  by_contra! h
  obtain ⟨s,hs,hpos⟩ := (energyStop_lt_iff 0 ω p.1).mp h
  have hdense : Dense (range d) := denseRange_denseSeq _
  obtain ⟨_,⟨n,rfl⟩,hlo,hhi⟩ := hdense.exists_between hs
  have hgood : samples (D.N ω) (d n) U δ M (fun r y => f r ω y = 0) := by
    intro q hq' hw
    by_contra hbad
    have hlt := hq'.1.2.trans_lt hhi
    exact hlt.not_ge (hmin q ⟨⟨⟨hq'.1.1,hlt.le.trans hp.1.1.2⟩,hq'.2⟩,hw,hbad⟩)
  have he := energy_zero_of_ae hf (hq n (hhi.le.trans hp.1.1.2) hgood)
  exact (hpos.trans_le (pathEnergy_mono f ω hlo.le)).ne (by simpa using he.symm)

end Unified.Theory11.BandClosure
