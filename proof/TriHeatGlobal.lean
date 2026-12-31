import TriHeatUniq

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
variable {f g : ScalarField Ω} {S : ℝ≥0} {η : ℝ}

open scoped RealInnerProductSpace
variable {R : ℝ≥0} {W : WhiteNoise P F}

theorem Fixed.white_short (hf : Fixed (WalshLine.integral W R) h k 0 η ν u f)
    (hk : 0 < k) (hu : Paths.PredictableField F.predictable u)
    (hη : 0 < η) (hSR : S ≤ R) :
    Fixed (WalshLine.integral W S) h k 0 η ν u f := by
  refine ⟨hf.good.short hSR,(hf.eqn.short hSR).trans ?_⟩
  filter_upwards [iterate_white W h hk hu hη hf.good ν,
    iterate_white W h hk hu hη (hf.good.short hSR) ν,
    vector_early W hSR ((hf.good.gField_mem h hk hu).field hη)] with ω h₁ h₂ h₃
  exact ((h₁.filter_mono (ae_mono (time_le hSR))).trans
    ((Filter.EventuallyEq.refl _ _).add h₃)).trans h₂.symm

/-- Select one representative by the first integer horizon covering each
positive time. The value at time zero is fixed to zero. -/
def glue (L : ℕ → ScalarField Ω) : ScalarField Ω :=
  fun t ω y => if 0 < t then L ⌈(t:ℝ)⌉₊ t ω y else 0

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem pred_glue {L : ℕ → ScalarField Ω} (hp : ∀ n, PredictableField F (L n)) :
    PredictableField F (glue L) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => z.1.1) :=
    (Picard.predictable_time (F:=F)).comp measurable_fst
  have he : Measurable (fun z : ℕ × ((ℝ≥0 × Ω) × ℝ) =>
      L z.1 z.2.1.1 z.2.1.2 z.2.2) := measurable_from_prod_countable_right hp
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    (he.comp ((NNReal.continuous_coe.measurable.comp ht).nat_ceil.prodMk measurable_id))
    measurable_const

omit [IsProbabilityMeasure P] in
theorem glue_eq {L : ℕ → ScalarField Ω} (T : ℕ)
    (he : ∀ n ≤ T, EqualOn P n (L n) (L T)) : EqualOn P T (glue L) (L T) := by
  have eq (n : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T,
      ⌈z.1⌉₊ = n → slice (L n) ω z = slice (L T) ω z := by
    by_cases hn : n ≤ T
    · have hm := he n hn
      filter_upwards [hm] with ω hw
      have hd : Clock.spaceTime n = ((volume : Measure ℝ).prod volume).restrict
          (Ioc (0:ℝ) n ×ˢ (univ : Set ℝ)) := by
        rw [← Measure.prod_restrict,Measure.restrict_univ,Clock.spaceTime,NNReal.coe_natCast]
      rw [hd] at hw
      have hw' := (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp hw
      filter_upwards [strip_time T,hw'.filter_mono
        (ae_mono (show Clock.spaceTime T ≤ (volume : Measure ℝ).prod volume from
          Measure.prod_mono Measure.restrict_le_self le_rfl))] with z hz hx
      intro hzn
      apply hx
      refine ⟨⟨hz.1,?_⟩,trivial⟩
      simpa only [← hzn,NNReal.coe_natCast] using Nat.le_ceil z.1
    filter_upwards with ω
    filter_upwards [strip_time T] with z hz
    intro heq
    exact (hn (heq ▸ (Nat.ceil_le.mpr (show z.1 ≤ (T:ℝ) by simpa using hz.2)))).elim
  filter_upwards [ae_all_iff.mpr eq] with ω hw
  filter_upwards [ae_all_iff.mpr hw,strip_time T] with z hz ht
  simp only [slice,glue,Real.toNNReal_pos.mpr ht.1,ite_true,Real.coe_toNNReal _ ht.1.le]
  exact hz _ rfl

theorem input_exact (h : RootAux.Admissible a γ) (k : ℕ) (u : Paths.Field Ω)
    (hf : ∀ ω y, f 0 ω y = 0) (S : ℝ≥0) :
    input S (gField h k u f) =
      fun t ω y => gField h k u f t ω y • Conv.atom S t y := by
  funext t ω y
  change (if 0 < t then (1 * gField h k u f t ω y) • Conv.atom S t y else 0) = _
  by_cases ht : 0 < t
  · simp [ht]
  have e : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
  simp [e,gField_eq,hf,Range.actual_zero]

theorem Fixed.white_signed (hf : Fixed (WalshLine.integral W T) h k 0 η ν u f)
    (hk : 0 < k) (hu : Paths.PredictableField F.predictable u)
    (hη : 0 < η) (hz : ∀ ω y, f 0 ω y = 0) :
    ∃ N, SignedAt (.white W) T ν f (gField h k u f) N := by
  have hi : InputL2 P F T (input T (gField h k u f)) :=
    ((hf.good.gField_mem h hk hu).field hη).drive_input _ (scalar_mul F 1)
  let N := Tail.walshMap Conv.basis W T (input T (gField h k u f))
  have hj := Tail.walshMap_spec Conv.basis W hi.pred hi.clock_two
  have he : WalshLine.vector W T (input T (gField h k u f)) T =ᵐ[P] N T :=
    (WalshLine.spec W T).identify hi hj
  refine ⟨N,?_,?_⟩
  · rw [← input_exact h k u hz]
    exact ⟨hi.pred,hi.clock_two,hj⟩
  filter_upwards [hf.eqn,iterate_white W h hk hu hη hf.good ν,he] with ω heq hw en
  refine (heq.trans hw).trans ?_
  rw [en]
  exact ((heat_eq T ν ω).add (Filter.EventuallyEq.refl _ _)).trans
    (((Lp.coeFn_add (Conv.init T ν) (N T ω)).filter_mono (ae_mono (le_plane T))).symm)

theorem white_signed (W : WhiteNoise P F) (h : RootAux.Admissible 2 γ) (hk : 0 < k)
    (ν : FiniteMeasure ℝ) (hu : Paths.PredictableField F.predictable u) :
    ∃ f, Signed (.white W) h k ν u f := by
  obtain ⟨η,hη,hl⟩ := choose_rate (WalshLine.integral W 0) 0 ((constants h).slope k)
  have hr (n : ℕ) : lipRate (WalshLine.integral W n) 0 η * (constants h).slope k < 1 := hl
  choose L hL using fun n : ℕ => fixed_exists (WalshLine.spec W n).adapt h hk hu hη (hr n) ν
  have hp := pred_glue (L:=L) (fun n => (hL n).good.1)
  refine ⟨glue L,hp,fun T => ?_⟩
  have he : EqualOn P T (glue L) (L T) := glue_eq T fun n hn =>
    (hL n).unique ((hL T).white_short hk hu hη (by exact_mod_cast hn))
      (WalshLine.spec W n).adapt hk hu hη (hr n)
  exact ((hL T).transfer (WalshLine.spec W T).adapt hk hu hη hp he.symm).white_signed
    hk hu hη (fun _ _ => by simp [glue])

theorem white_stages (W : WhiteNoise P F) (h : RootAux.Admissible 2 γ)
    (ν : FiniteMeasure ℝ) (hu : Paths.PredictableField F.predictable u)
    (cmp : LinearPositive (.white W)) : ∃ V, Approx (.white W) h ν u V :=
  all_stages hu cmp (fun _ hk => white_signed W h hk ν hu)

end SHEUnified.TriHeat
end
