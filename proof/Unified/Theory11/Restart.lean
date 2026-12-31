import Unified.Theory11.Ball

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

open Unified.Shift
variable {τ : Ω → ℝ≥0} {g : Ω × Point → ℝ}
  (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

variable [F.IsComplete μ] [F.IsRightContinuous] {L : Scheme P α M T}

/-- On the original clock the only active times are in (τ, τ+T]. -/
def futureField (P : Model D) (τ : Ω → ℝ≥0) (T : ℝ≥0) (M : ℝ) (i : ↥D)
    (Y : Ω → Path D) (z : Ω × Point) :=
  noise P (τ z.1) (τ z.1 + T) 0 M i (fun q => pre (Y z.1) q.1 i) z.2

omit m in
lemma futureField_eq (P : Model D) (τ : Ω → ℝ≥0) (hc : ∀ ω, IsCadlag (X ω))
    (T : ℝ≥0) (M : ℝ) (i : ↥D) :
    futureField P τ T M i (original τ X) = back τ (field P 0 T 0 M i X) :=
  funext fun z => (back_field P τ hc T 0 M i z.1 z.2).symm

variable {H : History L (randomPRM N hτ)}

/-- Simultaneous identity for the actual local integral. In particular both
sides may be evaluated at a random observation time. -/
theorem future_integral (hx : LocalStrong H a X) (i : ↥D) :
    ∃ I, Compensated N (futureField P τ T M i (original τ X)) I ∧
      Adapted F I ∧ (∀ ω, IsCadlag (fun t => I t ω)) ∧
      Compensated (randomPRM N hτ) (field P 0 T 0 M i X)
        (fun u ω => I (τ ω+u) ω - I (τ ω) ω) ∧
      ∀ᵐ ω ∂μ, ∀ u ≤ T, I (τ ω+u) ω - I (τ ω) ω = X ω u i - a ω i -
        ∫ v in Ioc 0 u, drift P (compensation α M) (X ω v) i ∂clock := by
  obtain ⟨J,hj,he⟩ := local_balance hx i
  obtain ⟨I,hi,ha,hc,hg⟩ := integral_restart hτ N hj.predictable (by
    intro z hz
    simp [field,noise,hz]) hj.localCost
  rw [futureField_eq P τ hx.reg.paths]
  refine ⟨I,hi,ha,hc,hg,?_⟩
  filter_upwards [hg.unique hj,he] with ω hw hh u hu
  exact (hw u).trans (hh u hu)

/-- The restarted solution, expressed entirely in original time coordinates. -/
structure After (P : Model D) (N : MarkedPRM α μ F) (τ : Ω → ℝ≥0) (T : ℝ≥0) (M : ℝ)
    (a : Ω → State D) (Y : Ω → Path D) : Prop where
  adapted : Adapted F (fun s ω => Y ω s)
  paths : ∀ ω, IsCadlag (Y ω)
  start : ∀ ω, Y ω (τ ω) = a ω
  pred : Measurable[F.predictable] (fun p : ℝ≥0 × Ω => pre (Y p.2) p.1)
  equation : ∀ i : ↥D, ∃ I, Compensated N (futureField P τ T M i Y) I ∧
    Adapted F I ∧ (∀ ω, IsCadlag (fun t => I t ω)) ∧
      ∀ᵐ ω ∂μ, ∀ t ∈ Icc (τ ω) (τ ω + T),
        IntegrableOn (fun v => drift P (compensation α M) (Y ω v) i) (Ioc (τ ω) t) clock ∧
        Y ω t i = a ω i + (∫ v in Ioc (τ ω) t, drift P (compensation α M) (Y ω v) i ∂clock)
          + (I t ω - I (τ ω) ω)

theorem original_equation (hx : LocalStrong H a X) :
    After P N τ T M a (original τ X) := by
  have ha := original_adapted hτ hx.reg
  have hc (ω) := original_cadlag τ ω (hx.reg.paths ω)
  refine ⟨ha,hc,?_,pre_predictable ha hc,?_⟩
  · intro ω
    simp [original,hx.reg.starts]
  intro i
  obtain ⟨I,hi,had,hc',_,he⟩ := future_integral hτ hx i
  refine ⟨I,hi,had,hc',?_⟩
  filter_upwards [he] with ω hw t ht
  refine ⟨(drift_int P _ t i (hc ω)).mono_set (Ioc_subset_Ioc bot_le le_rfl),?_⟩
  let u := t - τ ω
  have ht' : t = τ ω + u := (add_tsub_cancel_of_le ht.1).symm
  have hu : u ≤ T := tsub_le_iff_right.mpr (ht.2.trans_eq (add_comm _ _))
  rw [ht',original_add,original_drift,hw u hu]
  ring


/-- A single measurable cap reader suffices on the original space for all
starts known at the cut. No deterministic bound on the cut is needed. -/
theorem restart_family (L : Scheme P α M T) (N : MarkedPRM α μ F) :
    ∃ H : History L (randomPRM N hτ), ∀ a : Ω → State D, Measurable[hτ.measurableSpace] a →
      ∃ X, LocalStrong H a X ∧ (Integrable (fun ω => ‖a ω‖^2) μ → Strong H a X) ∧
        After P N τ T M a (original τ X) ∧
        Adapted (filtration hτ) (fun u ω => capMap L (a ω,shiftedMeasure N (τ ω) ω) u) ∧
        ∀ᵐ ω ∂μ, ∀ u ≤ T,
          capMap L (a ω,shiftedMeasure N (τ ω) ω) u = original τ X ω (τ ω+u) := by
  obtain ⟨H,h⟩ := cap_realization L (randomPRM N hτ)
  refine ⟨H,?_⟩
  intro a ha
  obtain ⟨X,hx,hi,had,he⟩ := h a (by rw [Shift.zero hτ]; exact ha)
  refine ⟨X,hx,hi,original_equation hτ hx,had,?_⟩
  filter_upwards [he] with ω hw u hu
  rw [original_add]
  exact (congrFun hw u).trans (congrArg (X ω) (min_eq_right hu))

variable {b : Ω → State D} {Y : Ω → Path D}

theorem restart_order (hx : LocalStrong H a X) (hy : LocalStrong H b Y) :
    ∀ᵐ ω ∂μ, a ω ≤ b ω → ∀ t ∈ Icc (τ ω) (τ ω+T),
      original τ X ω t ≤ original τ Y ω t ∧ (0 ≤ a ω → 0 ≤ original τ X ω t) := by
  filter_upwards [local_order hx hy] with ω hw hab t ht
  simp only [original,ht.1,ite_true]
  exact hw hab _ (tsub_le_iff_right.mpr (ht.2.trans_eq (add_comm _ _)))

theorem restart_pair (N : MarkedPRM α μ F) (P : Model D) (T : ℝ≥0) (hM : 0 < M)
    (ha : Measurable[hτ.measurableSpace] a) (hb : Measurable[hτ.measurableSpace] b)
    (hab : ∀ᵐ ω ∂μ, a ω ≤ b ω) :
    ∃ (L : Scheme P α M T) (H : History L (randomPRM N hτ)) (X Y : Ω → Path D),
      LocalStrong H a X ∧ LocalStrong H b Y ∧ After P N τ T M a (original τ X) ∧
      After P N τ T M b (original τ Y) ∧
      ∀ᵐ ω ∂μ, ∀ t ∈ Icc (τ ω) (τ ω+T),
        original τ X ω t ≤ original τ Y ω t ∧ (0 ≤ a ω → 0 ≤ original τ X ω t) := by
  obtain ⟨L⟩ := scheme_exists P α hM T
  obtain ⟨H,h⟩ := restart_family hτ L N
  obtain ⟨X,hx,_,ex,_⟩ := h a ha
  obtain ⟨Y,hy,_,ey,_⟩ := h b hb
  refine ⟨L,H,X,Y,hx,hy,ex,ey,?_⟩
  filter_upwards [restart_order hτ hx hy,hab] with ω hw ho using hw ho

/-- Uniqueness against any covering family on the same future PRM. -/
theorem restart_unique (hx : LocalStrong H a X)
    (σ : ℕ → Ω → WithTop ℝ≥0) (W : ℕ → Ω → Path D)
    (hl : ∀ k, Layer P (randomPRM N hτ) 0 M T (σ k) (W k))
    (hi : ∀ k, ∀ᵐ ω ∂μ, localStart a k ω = W k ω 0)
    (hy : ∀ᵐ ω ∂μ, ∃ k : ℕ, ‖a ω‖ ≤ k ∧ (T : WithTop ℝ≥0) ≤ σ k ω ∧
      ∀ u ≤ T, Y ω (τ ω+u) = W k ω u) :
    ∀ᵐ ω ∂μ, EqOn (original τ X ω) (Y ω) (Icc (τ ω) (τ ω+T)) := by
  have he := local_unique (Y := fun ω u => Y ω (τ ω+u)) hx σ W hl hi (by
    filter_upwards [hy] with ω hw
    obtain ⟨k,hk,hs,hg⟩ := hw
    exact ⟨k,hk,hs,fun u hu => hg u hu⟩)
  filter_upwards [he] with ω hw t ht
  have hu : t - τ ω ≤ T := tsub_le_iff_right.mpr (ht.2.trans_eq (add_comm _ _))
  simpa only [original,ht.1,ite_true,add_tsub_cancel_of_le ht.1] using hw (mem_Iic.mpr hu)



/-- Isometric integral versions on both clocks. Only the càdlàg realization
is evaluated at the random cut, never an arbitrary fixed-time representative. -/
theorem square_restart (N : MarkedPRM α μ F)
    (hg : MarkedPredictable (filtration hτ) g) (h0 : ∀ z, z.2.1 = 0 → g z = 0)
    (hf : MemLp g 2 (μ.prod (intensity α))) :
    ∃ I, Compensated N (back τ g) I ∧ Adapted F I ∧ (∀ ω, IsCadlag (fun t => I t ω)) ∧
      (∀ t, I t =ᵐ[μ] N.process (back_pred hτ hg) (back_square hτ hg h0 hf) t) ∧
      (∀ t, (fun ω => I (τ ω + t) ω - I (τ ω) ω) =ᵐ[μ]
        (randomPRM N hτ).process hg hf t) ∧
      ∀ (J : ℝ≥0 → Ω → ℝ), (∀ᵐ ω ∂μ, IsCadlag (fun t => J t ω)) →
        (∀ t, J t =ᵐ[μ] (randomPRM N hτ).process hg hf t) →
        ∀ᵐ ω ∂μ, ∀ t, I (τ ω+t) ω - I (τ ω) ω = J t ω := by
  have ht : IsStoppingTime F (fun _ => (⊤ : WithTop ℝ≥0)) := by intro u; simp
  have ht' : IsStoppingTime (filtration hτ) (fun _ => (⊤ : WithTop ℝ≥0)) := by intro u; simp
  let K : Localization α μ F (back τ g) :=
    ⟨fun _ _ => ⊤,fun _ => ht,fun _ => stopped_memLp ht (back_square hτ hg h0 hf),
      fun _ => ae_of_all _ fun _ => ⟨0,le_top⟩⟩
  let R : Localization α μ (filtration hτ) g :=
    ⟨fun _ _ => ⊤,fun _ => ht',fun _ => stopped_memLp ht' hf,
      fun _ => ae_of_all _ fun _ => ⟨0,le_top⟩⟩
  obtain ⟨I,hi,ha,hc,he⟩ := integral_restart hτ N hg h0 R.cost_finite
  have hu (t) := (randomPRM N hτ).localized_of_square hg R hf t
  refine ⟨I,hi,ha,hc,fun t => (hi.isIntegral.localized_eq (back_pred hτ hg) K t).trans
    (N.localized_of_square _ _ _ _),fun t => (he.isIntegral.localized_eq hg R t).trans (hu t),?_⟩
  intro J hj hv
  exact he.isIntegral.localized_unique hg R hj (fun t => (hv t).trans (hu t).symm)


end Unified.Theory11
