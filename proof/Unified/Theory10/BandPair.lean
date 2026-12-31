import Unified.Theory10.BandConvergence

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

def BandPair (S : ℝ≥0) (U : Set ℝ) (δ M : ℝ) (f : ℝ≥0 × ℝ → ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (z : Ω → ℝ) (J : ℝ≥0 → Ω → ℝ) (r : Ω → ℝ) : Prop :=
  Compensated D (bandNoise S U δ M c u f) J ∧
  ∀ᵐ ω ∂P, r ω = z ω + J S ω - tailRead a S U M c u f ω

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem common_shift {x y : ℕ → Ω → ℝ} {X Y : Ω → ℝ}
    (hx : TendstoInMeasure P x atTop X) (hy : TendstoInMeasure P y atTop Y)
    (z : Ω → ℝ) : TendstoInMeasure P (fun n ω => z ω + x n ω - y n ω) atTop
      (fun ω => z ω + X ω - Y ω) := by
  rw [tendstoInMeasure_iff_dist] at hx hy ⊢
  intro b hb
  have hl := (hx _ (half_pos hb)).add (hy _ (half_pos hb))
  rw [zero_add] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le) ?_
  intro n
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hw
  simp only [mem_ofPred_eq,mem_union,Real.dist_eq] at hw ⊢
  by_contra! h
  have h1 := abs_lt.mp h.1
  have h2 := abs_lt.mp h.2
  exact (not_lt.mpr hw) (abs_lt.mpr ⟨by linarith,by linarith⟩)

include hu hb hm hc in
theorem band_pair_limit (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B)
    (hε : ∀ n, 0 ≤ ε n) (he : Tendsto ε atTop (𝓝 0))
    (hn : ∀ n, BandPair D S U (ε n) M f c (H n) z (J n) (r n))
    (h : PairAt D U S M f c u z J₀ r₀) :
    TendstoInMeasure P r atTop r₀ := by
  have hj := band_jump_limit D hu hm hc hS hh hf hB hε he (fun n => (hn n).1) h.1
  have hd := tail_read_limit hu hb hc a M hS hh hf hB
  exact (common_shift hj hd z).congr (fun n => (hn n).2.mono fun _ e => e.symm)
    (h.2.mono fun _ e => e.symm)

def bandValue (S : ℝ≥0) (U : Set ℝ) (δ M : ℝ) (f : ℝ≥0 × ℝ → ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (z : Ω → ℝ) (ω : Ω) :=
  z ω + D.value (bandNoise S U δ M c u f) S ω - tailRead a S U M c u f ω

variable {δ : ℝ}

include hu hb in
omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem band_one (hδ : 0 < δ) (M : ℝ) (hs : testSquare P S U (weighted c u f)) (a : Index) :
    LocalOne a P (bandNoise S U δ M c u f) := by
  intro t
  filter_upwards [large_local hu hb hδ hs a t] with ω hw
  refine lt_of_le_of_lt (lintegral_mono ?_) hw
  intro p
  by_cases hp : p ∈ Ioc 0 S ×ˢ U ×ˢ Ioc δ M
  · have h : p ∈ Ioc 0 S ×ˢ U ×ˢ Ioi δ := ⟨hp.1,hp.2.1,hp.2.2.1⟩
    simp only [bandNoise,markPart,indicator_of_mem hp,indicator_of_mem h,le_refl]
  simp [bandNoise,markPart,hp]

include hu hb hc in
theorem value_pair (hδ : 0 < δ) (M : ℝ) (hp : PredictableField F u) (hs : Square P S univ u)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B) (z : Ω → ℝ) :
    BandPair D S U δ M f c u z (D.value (bandNoise S U δ M c u f))
      (bandValue D S U δ M f c u z) := by
  have hi := band_one (c := c) (u := u) (f := f) hu hb hδ M (backward_sq hc hp hs hf hB) a
  have hv : MarkedPredictable F (bandNoise S U δ M c u f) :=
    part_pred hu measurableSet_Ioc (read_pred hc hp hf)
  exact ⟨((D.canonical_iff _ _).mp (D.converges_one hv hi)).compensated hv hi.localCost,
    ae_of_all _ fun _ => rfl⟩

include hu hb hm hc in
theorem value_limit (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B)
    (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (h : PairAt D U S M f c u z J₀ r₀) :
    TendstoInMeasure P (fun n => bandValue D S U (ε n) M f c (H n) z) atTop r₀ :=
  band_pair_limit D hu hb hm hc hS hh hf hB (fun n => (hε n).le) he
    (fun n => value_pair D hu hb hc (hε n) M (hh.pred n)
      ((hh.sq n).mono fun _ hs => hs.mono_measure (box_mono hS _)) hf hB z) h

end Unified.Theory10
