import Unified.Theory10.BandPair

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}
open Unified.Gaussian
open scoped BoundedContinuousFunction
variable {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {X : ℕ → Ω → FiniteMeasure ℝ} {Y : Ω → FiniteMeasure ℝ}
    {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Z : (ℝ → ℝ) → Ω → ℝ}
variable {ξ ν : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n} {q : Ω × ℝ≥0 × ℝ → ℝ}
variable {ε : ℕ → ℝ} {J : ℕ → ℝ≥0 → Ω → ℝ} {J₀ : ℝ≥0 → Ω → ℝ}
    {r : ℕ → Ω → ℝ} {r₀ z : Ω → ℝ}

variable {δ : ℝ}

include hu hb in
omit m in
theorem strip_drift (a : Index) (hδ : 0 < δ) (hd : δ ≤ M)
    (hs : MemLp f 2 (box S U)) :
    (∫ p in Ioc 0 S ×ˢ U ×ˢ Ioc δ M, p.2.2 * f (p.1,p.2.1) ∂intensity a) =
    (∫ z in Ioi δ, z ∂marks a) * (∫ p, f p ∂box S U) -
    (∫ z in Ioi M, z ∂marks a) * (∫ p, f p ∂box S U) := by
  let B := upperBand a S hu hb hδ
  let C := upperBand a S hu hb (hδ.trans_le hd)
  have sub : C.carrier ⊆ B.carrier := fun _ h => ⟨h.1,h.2.1,hd.trans_lt h.2.2⟩
  have e : Ioc 0 S ×ˢ U ×ˢ Ioc δ M = B.carrier \ C.carrier := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,fun h => (not_lt.mpr hp.2.2.2) h.2.2⟩
    intro hp
    exact ⟨hp.1.1,hp.1.2.1,hp.1.2.2,le_of_not_gt fun h => hp.2 ⟨hp.1.1,hp.1.2.1,h⟩⟩
  obtain ⟨hi,he⟩ := tail_integral hu hb hδ a S f hs
  have he' := (tail_integral hu hb (hδ.trans_le hd) a S f hs).2
  simp only [smul_eq_mul] at hi he he'
  rw [e,setIntegral_sdiff C.measurable hi sub,he,he']
  rfl

/-- Finite band as an uncompensated PRM integral plus the potential
for the entire tail above the lower cutoff. -/
def rawRead (S : ℝ≥0) (U : Set ℝ) (δ M : ℝ) (f : ℝ≥0 × ℝ → ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (z : Ω → ℝ) (ω : Ω) :=
  z ω + (∫ p in Ioc 0 S ×ˢ U ×ˢ Ioc δ M,
    p.2.2 * weighted c u f ω (p.1,p.2.1) ∂D.N ω) - tailRead a S U δ c u f ω

include hu hb in
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem band_raw (hδ : 0 < δ) (hd : δ ≤ M) (z : Ω → ℝ)
    (hs : testSquare P S U (weighted c u f)) :
    bandValue D S U δ M f c u z =ᵐ[P] rawRead D S U δ M f c u z := by
  let B := Ioc 0 S ×ˢ U ×ˢ Ioc δ M
  have hm : MeasurableSet B := measurableSet_Ioc.prod (hu.prod measurableSet_Ioc)
  have e : {p : Point | p.1 ≤ S} ∩ B = B :=
    inter_eq_self_of_subset_right fun _ h => h.1.2
  filter_upwards [hs] with ω hw
  let g := fun p : Point => p.2.2 * weighted c u f ω (p.1,p.2.1)
  change z ω + ((∫ p in {p : Point | p.1 ≤ S}, B.indicator g p ∂D.N ω) -
    ∫ p in {p : Point | p.1 ≤ S}, B.indicator g p ∂intensity a) - _ = _
  rw [setIntegral_indicator hm,setIntegral_indicator hm,e]
  have hi := strip_drift hu hb a hδ hd (S := S) (f := weighted c u f ω) hw
  unfold rawRead tailRead tailDrift
  unfold B g
  rw [hi]
  unfold box
  ring

include hu hb hm hc in
theorem raw_limit (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B)
    (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (h : PairAt D U S M f c u z J₀ r₀) :
    TendstoInMeasure P (fun n => rawRead D S U (ε n) M f c (H n) z) atTop r₀ := by
  refine (value_limit D hu hb hm hc hS hh hf hB hε he h).congr' ?_ EventuallyEq.rfl
  filter_upwards [he.eventually (gt_mem_nhds hm)] with n hn
  have hs : Square P S univ (H n) :=
    (hh.sq n).mono fun _ hw => hw.mono_measure (box_mono hS _)
  exact band_raw D hu hb (hε n) hn.le z (backward_sq hc (hh.pred n) hs hf hB)

end Unified.Theory10
