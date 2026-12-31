import SHEUnified.R3.StrongFamily
import SHEUnified.R3.WindowRecords

open MeasureTheory Filter Topology Set Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} {L : Model D}
    {N : ℤ → Ω → Measure Raw} {V W : Start D → ChainField Ω}

/-- Physical acceptance rate and the list of actual accepted marks.
There is no deterministic threshold cap on the global process. -/
def jumpRate (L : Model D) (W : ChainField Ω) (i : ↥D) (p : ℝ≥0 × Ω) : ℝ :=
  L.l * L.e i.val * (W p i.val) ^ L.α

def actualList (L : Model D) (N : ℤ → Ω → Measure Raw) (W : ChainField Ω)
    (i : ↥D) (T : ℝ≥0) (ω : Ω) :=
  Events.read (N i.val ω) (Events.accept (jumpRate L W i) ω ∩ Source.past T)

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}

theorem predictable_rate (H : StrongFamily L P F N V W) (x : Start D) (i : ↥D) :
    Measurable[F.predictable] (jumpRate L (W x) i) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact measurable_const.mul (((measurable_pi_apply i.val).comp (H.predictable x)).pow_const L.α)

/-- The compact mass bound gives a path-dependent bound on the threshold
at every positive left limit as well. -/
theorem rate_local_bound (H : StrongFamily L P F N V W) (x : Start D) {ω : Ω}
    (h : GlobalDynamics L N x.val (V x) (W x) ω) (i : ↥D) (T : ℝ≥0) :
    ∃ b : ℝ, ∀ t ≤ T, jumpRate L (W x) i (t,ω) ≤ b := by
  obtain ⟨R,hR⟩ := h.bounded T
  refine ⟨max (jumpRate L (W x) i (0,ω)) (L.l * (R / L.l) ^ L.α),?_⟩
  intro t ht
  rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with h0 | h0
  · rw [← h0]
    exact le_max_left _ _
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,h0⟩
  have hc : Continuous (fun a : ℝ => L.l * L.e i.val * a ^ L.α) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (zero_le_one.trans L.hα.le)))
  have limit : Tendsto (fun s => jumpRate L (V x) i (s,ω)) (𝓝[<] t)
      (𝓝 (jumpRate L (W x) i (t,ω))) :=
    (hc.tendsto _).comp (h.left t h0 i i.property)
  refine le_trans (le_of_tendsto limit ?_) (le_max_right _ _)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have pos : ∀ j ∈ D, 0 ≤ V x (s,ω) j := fun j _ => (H.nonnegative x (s,ω) j).1
  exact (Unified.Theory13.threshold L.hl L.hα pos
    (hR s ((show s < t from hs).le.trans ht)).le i.property (L.binary i i.property)).2

theorem actual_records [IsProbabilityMeasure P] (C : CommonDriver L P F N)
    (H : StrongFamily L P F N V W) :
    ∀ᵐ ω ∂P, ∀ (x : Start D) (i : ↥D) (T : ℝ≥0),
      Events.Records (N i.val ω) (Events.accept (jumpRate L (W x) i) ω ∩ Source.past T)
        (actualList L N (W x) i T ω) ∧
      ∀ p, p ∈ actualList L N (W x) i T ω ↔
        (i.val,p) ∈ acceptedMarks L N (W x) ω ∧ p.1 ≤ T := by
  have win := fun T => (C.axis T).toSite
  filter_upwards [H.paths,all_windows win,common_simple win] with ω h hw ok x i T
  obtain ⟨_,hb⟩ := rate_local_bound H x (h.1 x) i T
  have hrec := accepted_window hw i hb
  unfold actualList
  rw [hrec.read_eq]
  refine ⟨hrec,?_⟩
  intro p
  rw [hrec.mem]
  constructor
  · rintro ⟨⟨⟨ha,hq⟩,ht⟩,hm⟩
    have hp : (i,p) ∈ points D (positive N) ω := by
      change 1 ≤ positive N i.val ω {p}
      rwa [positive_atom _ _ _ ha]
    obtain ⟨hs,hz⟩ := ok.2 _ hp
    exact ⟨⟨i.property,hm,hs,hz,ha,hq⟩,ht⟩
  · rintro ⟨⟨_,hm,_,_,ha,hq⟩,ht⟩
    exact ⟨⟨⟨ha,hq⟩,ht⟩,hm⟩

end SHEUnified.R3
