import Unified.Theory11.Forever
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {M : ℝ} {s t T u : ℝ≥0}
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X Y : Ω → Path D}
    {x y : Path D} {a b : Ω → State D} {τ r : Ω → ℝ≥0}
    {g f : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}


open Unified.Shift

def high (n : ℕ) : ℝ := (n : ℝ)+1

lemma high_pos (n : ℕ) : 0 < high n := by unfold high; positivity

def schemes (P : Model D) (α : Index) (T : ℝ≥0) (n : ℕ) :=
  Classical.choice (scheme_exists P α (high_pos n) T)

/-- On every fixed horizon, all sufficiently high caps yield the very same
trajectory on the given sample. No uniform bound in the sample is used. -/
theorem eventual_cap [F.IsComplete μ] [F.IsRightContinuous]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hx : FullAfter P N τ T a X) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ u ≤ T,
      X ω (τ ω+u) = capMap (schemes P α T n) (a ω,shiftedMeasure N (τ ω) ω) u := by
  let S := fun n => actualSchedule hτ (observations14 N) P (high_pos n) T
  have aux (n : ℕ) : ∀ᵐ ω ∂μ, (S n).point 0 ω = 0 → ∀ u ≤ T,
      X ω (τ ω+u) = capMap (schemes P α T n) (a ω,shiftedMeasure N (τ ω) ω) u := by
    obtain ⟨Y,hy,hb,he⟩ := cap_extension hx ((S n).step 0) (high_pos n) hτ
      (fun _ => le_rfl) ((S n).bound _) ((S n).idle _)
    change After P N τ T (high n) (fun ω => X ω (τ ω)) Y at hy
    rw [funext hx.start] at hy
    filter_upwards [he,after_reader hτ (schemes P α T n) hy] with ω hw hv hp u hu
    have hr : (S n).time 1 ω = τ ω + T := by
      change markEnd (τ ω + T) ((S n).point 0 ω) = _
      simp [hp,markEnd]
    have ht := hb ω
    change EqOn (X ω) (Y ω) (Ico (τ ω) ((S n).time 1 ω)) at ht
    rw [hr] at ht
    rw [nextStart,hp,raise_zero P (high_pos n),hr] at hw
    apply Eq.trans _ (hv u hu)
    rcases hu.lt_or_eq with hl|hl
    · exact ht ⟨le_self_add,add_lt_add_right hl _⟩
    rwa [hl]
  filter_upwards [above_exists hτ (observations14 N) P one_pos T,ae_all_iff.mpr aux,
    ae_all_iff.mpr fun n => ((S n).step 0).one] with ω hw hv ho
  obtain ⟨l,hl⟩ := hw
  obtain ⟨B,hB⟩ := (l.finite_toSet.image (fun p => p.2.2)).bddAbove
  obtain ⟨k,hk⟩ := exists_nat_ge B
  filter_upwards [eventually_ge_atTop k] with n hn
  apply hv n
  obtain hz|⟨hs,ht,hp,i,hi⟩ := (ho n).endpt
  · exact hz
  have hu : (S n).point 0 ω ∈ l := by
    apply (hl.mem _).mpr
    rw [ht]
    exact ⟨⟨hs,(S n).bound _ ω⟩,hp ▸ one_ne_zero,i,hi.1,
      (show 1 ≤ high n from le_add_of_nonneg_left (Nat.cast_nonneg n)).trans_lt hi.2⟩
  have hle := hB (mem_image_of_mem (fun p : Point => p.2.2) hu)
  exact (hi.2.not_ge (hle.trans ((hk.trans (Nat.cast_le.mpr hn)).trans (le_add_of_nonneg_right zero_le_one)))).elim

/-- Coordinate sigma algebra. For each query time use a fixed integer
horizon containing it. The cap readers inspect only the requested prefix. -/
def flowMap (P : Model D) (α : Index) (z : State D × Measure Point) (u : ℝ≥0) :=
  limUnder atTop (fun n => capMap (schemes P α ⌈u⌉₊ n) z u)

theorem flowMap_measurable (P : Model D) (α : Index) : Measurable (flowMap P α) := by
  apply Measurable.of_eval
  intro u
  exact (StronglyMeasurable.limUnder (l := atTop) (fun n =>
    ((measurable_pi_apply u).comp (capMap_measurable (schemes P α ⌈u⌉₊ n))).stronglyMeasurable)).measurable

theorem flowMap_causal (P : Model D) (α : Index) (b : State D) {ν ρ : Measure Point}
    (he : ν.restrict {q : Point | q.1 ∈ Ioc 0 t} = ρ.restrict {q : Point | q.1 ∈ Ioc 0 t}) :
    EqOn (flowMap P α (b,ν)) (flowMap P α (b,ρ)) (Iic t) := by
  intro u hu
  unfold flowMap
  exact congrArg (limUnder atTop) (funext fun n =>
    capMap_causal (schemes P α ⌈u⌉₊ n) b he hu)

theorem forever_reader [F.IsComplete μ] [F.IsRightContinuous]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hx : Forever P N τ a X) :
    ∀ᵐ ω ∂μ, ∀ u, X ω (τ ω+u) = flowMap P α (a ω,shiftedMeasure N (τ ω) ω) u := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ => eventual_cap hτ (hx k)] with ω hw u
  symm
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [hw ⌈u⌉₊] with n hn using hn u (Nat.le_ceil u)


theorem flowMap_adapted [F.IsComplete μ] [F.IsRightContinuous]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hx : Forever P N τ a X) :
    Adapted (filtration hτ) (fun u ω => flowMap P α (a ω,shiftedMeasure N (τ ω) ω) u) := by
  intro u B hB
  have hm := sample_vector (stopping hτ u) (hx 0).adapted (hx 0).paths
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := μ) (i := u) (𝓕 := filtration hτ) (hm hB)
  filter_upwards [forever_reader hτ hx] with ω hw
  simp only [mem_preimage,hw]

/-- Realization on every given filtered space with the same causal map
for all finite initial vectors. Null sets are for each given start. -/
theorem strong_continuation [F.IsComplete μ] [F.IsRightContinuous]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (N : MarkedPRM α μ F)
    (P : Model D) (ha : Measurable[hτ.measurableSpace] a) :
    ∃ X, Forever P N τ a X ∧
      (∀ᵐ ω ∂μ, ∀ u, X ω (τ ω+u) = flowMap P α (a ω,shiftedMeasure N (τ ω) ω) u) ∧
      Adapted (filtration hτ) (fun u ω => flowMap P α (a ω,shiftedMeasure N (τ ω) ω) u) ∧
      (∀ Y, Forever P N τ a Y → ∀ᵐ ω ∂μ, EqOn (X ω) (Y ω) (Ici (τ ω))) ∧
      ∀ b Y, Forever P N τ b Y → ∀ᵐ ω ∂μ, a ω ≤ b ω → ∀ t ≥ τ ω,
        X ω t ≤ Y ω t ∧ (0 ≤ a ω → 0 ≤ X ω t) := by
  obtain ⟨X,hx⟩ := forever_exists hτ N P ha
  exact ⟨X,hx,forever_reader hτ hx,flowMap_adapted hτ hx,
    fun _ hy => forever_unique hτ hx hy,fun _ _ hy => forever_order hτ hx hy⟩

/-- Consistency at a further finite stop for each given pair of paths.
The very same future measure is used on both sides. -/
theorem ordered_restart [F.IsComplete μ] [F.IsRightContinuous]
    (hr : IsStoppingTime F (fun ω => (r ω : WithTop ℝ≥0)))
    (hx : Forever P N τ a X) (hy : Forever P N τ b Y) (hs : ∀ ω, τ ω ≤ r ω) :
    ∀ᵐ ω ∂μ, ∀ u,
      X ω (r ω+u) = flowMap P α (X ω (r ω),shiftedMeasure N (r ω) ω) u ∧
      Y ω (r ω+u) = flowMap P α (Y ω (r ω),shiftedMeasure N (r ω) ω) u ∧
      (X ω (r ω) ≤ Y ω (r ω) → X ω (r ω+u) ≤ Y ω (r ω+u)) := by
  have hu := forever_restrict hx hs
  have hv := forever_restrict hy hs
  filter_upwards [forever_reader hr hu,forever_reader hr hv,forever_order hr hu hv]
    with ω h1 h2 h3 u using ⟨h1 u,h2 u,fun h => (h3 h _ le_self_add).1⟩


end Unified.Theory11
