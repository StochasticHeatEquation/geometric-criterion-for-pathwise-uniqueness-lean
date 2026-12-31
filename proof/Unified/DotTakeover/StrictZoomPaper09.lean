import Unified.DotTakeover.Zoom18.OrdinaryImports
import Unified.Local18.JumpFour
import Unified.Theory11.OuterHit
import Unified.Local17.FocusedMany
import Unified.DotTakeover.SpectralRadiusPaper
import Unified.Local17.PhysicalHit
import Unified.Local17.LateMiss

/- Candidate at 3eb20b1. No eigenfunction, auxiliary weight or b < 1/16. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical Unified.Local18.Jumps
open Unified.Theory14.StrictVisits
open scoped NNReal ENNReal ENat

namespace SHEUnified.Group09
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : Law} {α γ b M C r : ℝ}

/-- There cannot be a nonzero positive measure jump at deterministic time 1.
The terminal heat test is integrable by heatProjection, before using Levy. -/
theorem terminal_no_jump
    (hb : b ∈ Ioo (0 : ℝ) 1) (proj : heatProjection P G X)
    (cad : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (ord : ∀ᵐ ω ∂P, StateOrder (fun t => X t ω)) :
    ∀ᵐ ω ∂P, X 1 ω = Function.leftLim (fun t => X t ω) 1 := by
  let F := past G hb.1 hb.2
  let f := fun ω => HeatStart.evolve (X 1 ω) 1 0
  let g := P[f | ⨆ i, F i]
  have hf : Integrable f P := by
    simpa only [zero_add,Real.toNNReal_one,f] using
      (proj 0 1 1 0 le_rfl one_pos one_pos).1
  have hg : Integrable g P := integrable_condExp
  have pe (i : ℕ) :
      P[f | F i] =ᵐ[P] fun ω =>
        backward (fun t => X t ω) 2 0 (whenPast b i) := by
    have h0 := sub_nonneg.mpr (pow_le_one₀ hb.1.le hb.2.le (n := i))
    have h := (proj (1-b^i) (b^i) 1 0 h0 (pow_pos hb.1 i) one_pos).2
    rw [sub_add_cancel,Real.toNNReal_one] at h
    have e : 2 - (whenPast b i : ℝ) = b^i + 1 := by
      rw [whenPast,Real.coe_toNNReal _ h0]
      ring
    simp only [backward,e]
    exact h
  have gl : ∀ᵐ ω ∂P, g ω =
      HeatStart.evolve (Function.leftLim (fun t => X t ω) 1) 1 0 := by
    filter_upwards [cad,ae_all_iff.mpr pe,
      MeasureTheory.tendsto_ae_condExp (μ := P) (ℱ := F) f] with ω hω he ht
    have hm := (moving (Y := fun t => X t ω) (s := 1) 0
      (show ((1:ℝ≥0):ℝ) < 2 by norm_num) nhdsWithin_le_nhds
      (hω.tendsto_nhdsLT_leftLim 1)).comp (approach hb.1 hb.2)
    rw [NNReal.coe_one,show (2:ℝ)-1=1 by norm_num] at hm
    exact tendsto_nhds_unique (ht.congr he) hm
  have nn : 0 ≤ᵐ[P] fun ω => f ω - g ω := by
    filter_upwards [gl,ord] with ω he ho
    change 0 ≤ f ω - g ω
    rw [he]
    exact sub_nonneg.mpr (integral_mono_measure (ho 1 one_pos)
      (ae_of_all _ fun _ => heatKernel_nonneg _ _)
      (HeatStart.slice_integrable (X 1 ω) one_pos 0))
  have heq : (∫ ω, g ω ∂P) = ∫ ω, f ω ∂P :=
    integral_condExp (iSup_le F.le)
  have ze := (integral_eq_zero_iff_of_nonneg_ae nn (hf.sub hg)).mp
    (by rw [integral_sub hf hg,heq,sub_self])
  filter_upwards [gl,ord,ze] with ω hl ho hz
  obtain ⟨ν,hν⟩ := positive_jump ho 1 one_pos
  have hh : HeatStart.evolve (X 1 ω) 1 0 =
      HeatStart.evolve (Function.leftLim (fun t => X t ω) 1) 1 0 :=
    (sub_eq_zero.mp hz).trans hl
  rw [centered,centered] at hh
  unfold Unified.Local17.Physical.moment at hh
  rw [← hν,integral_add_measure (moment_int ν one_pos) (moment_int _ one_pos)] at hh
  have z : ν = 0 := by
    by_contra hn
    have hpos : 0 < Unified.Local17.Physical.moment ν 1 := moment_pos ⟨ν,hn⟩ one_pos
    unfold Unified.Local17.Physical.moment at hpos
    linarith only [hh,hpos]
  rw [z,FiniteMeasure.toMeasure_zero,zero_add] at hν
  exact FiniteMeasure.toMeasure_injective hν.symm

/-- Kernel probabilities are the conditional expectations of the small
window indicators. The event S ranges over the entire discrete past. -/
theorem small_window_conditional {F : Filtration ℕ m} {i : ℕ} {A : Set Ω}
    (hA : MeasurableSet A) (U : Set FM) (hU : MeasurableSet U)
    (Zs : Ω → FM) (hm : Measurable[F i] Zs) [IsMarkovKernel (K 1)]
    (tr : ∀ S : Set Ω, MeasurableSet[F i] S →
      P (S ∩ A) = ∫⁻ ω in S, K 1 (Zs ω) U ∂P) :
    (fun ω => (K 1 (Zs ω)).real U) =ᵐ[P] P[flag A | F i] := by
  let q := fun ω => K 1 (Zs ω) U
  have mq : Measurable[F i] q := ((K 1).measurable_coe hU).comp hm
  have mq' : Measurable q := mq.mono (F.le i) le_rfl
  have iq : Integrable (fun ω => (q ω).toReal) P := by
    refine Integrable.of_bound mq'.ennreal_toReal.aestronglyMeasurable 1 ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact measureReal_le_one (μ := K 1 (Zs ω)) (s := U)
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le i)
    (show Integrable (flag A) P from (integrable_const _).indicator hA) (fun _ _ _ => iq.integrableOn)
    ?_ mq.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable
  intro S hS _
  change (∫ ω in S, (q ω).toReal ∂P) = ∫ ω in S, flag A ω ∂P
  rw [integral_toReal mq'.aemeasurable
      (ae_of_all _ fun ω => measure_lt_top (K 1 (Zs ω)) U),
    flag,setIntegral_indicator hA,setIntegral_const,smul_eq_mul,mul_one,
    measureReal_def,tr S hS] <;> rfl

theorem visits_lower (actual : actualLaw.{v} K α γ)
    (hX : realizedHeat K α (Cover11.translated 0) P G X u)
    (hb : b ∈ Ioo (0:ℝ) 1) (hm : 0 < M) :
    let F := past G hb.1 hb.2
    ∃ c : ℕ → ℝ, (∀ j, 0 < c j) ∧
      ∀ i a j, ∀ᵐ ω ∂P, ω ∈ visitEvent (powerIndex α γ) b M X i a →
        c j ≤ P[flag (many (terminalBoundary X) j) | F i] ω := by
  intro F
  letI : IsMarkovKernel (K 1) := ZoomAccess.actual_markov actual 1
  have pick (j : ℕ) : ∃ d : ℝ, 0 < d ∧
      ∀ ν ∈ lateBox M, d ≤ ZoomHits.H K (j+1) ν := by
    by_cases he : (lateBox M).Nonempty
    · obtain ⟨d,hd,h,_⟩ := ZoomHits.many_lower actual (j+1) (Nat.succ_pos _) M hm he
      exact ⟨d,hd,h⟩
    · exact ⟨1,one_pos,fun ν h => (he ⟨ν,h⟩).elim⟩
  choose c hc lower using pick
  refine ⟨c,hc,?_⟩
  intro i a j
  let x := visitCenter b a
  let k := powerIndex α γ
  let Zs := levels k b X x i
  let W := Ioo (x - Real.sqrt (b^i)) (x + Real.sqrt (b^i))
  let A : Set Ω := {ω | ((j+1 : ℕ) : ℕ∞) ≤ (terminalBoundary X ω ∩ W).encard}
  let B := many (terminalBoundary X) j
  have had : Measurable (X 1) := hX.1.adapted.measurable
  have ma : MeasurableSet A := had (many_boundary_borel (j+1) (W := W) isOpen_Ioo)
  have mb : MeasurableSet B := had (many_two_borel j)
  have sub : A ⊆ B := fun ω hw =>
    le_trans hw (Set.encard_mono (Set.inter_subset_inter_right _ (visitCenter_inside hb i a)))
  have bound : flag A ≤ᵐ[P] flag B := by
    refine ae_of_all _ fun ω => ?_
    by_cases hw : ω ∈ A
    · simp [flag,hw,sub hw]
    · by_cases hv : ω ∈ B <;> simp [flag,hw,hv]
  have mono := condExp_mono (m := F i) (show Integrable (flag A) P from (integrable_const _).indicator ma)
    (show Integrable (flag B) P from (integrable_const _).indicator mb) bound
  have ms : Measurable[F i] Zs :=
    (focus_meas _ _ _).comp (hX.1.adapted (whenPast b i))
  have hpast : ∀ n, F n = G (1-b^n).toNNReal := fun _ => rfl
  have cond := small_window_conditional (K := K) (F := F) (i := i)
    ma (unitMany (j+1)) (many_unit_borel _) Zs ms
    (actual_focused_many_transition actual hX hb hpast (visitCenter b) i a j)
  filter_upwards [cond,mono] with ω he le hw
  exact ((lower j (Zs ω) hw).trans_eq he).trans le

theorem translated_hit (actual : actualLaw.{v} K α γ)
    (hX : realizedHeat K α (Cover11.translated 0) P G X u) :
    0 < P (Cover11.hit (terminalBoundary X) (Icc (-1) 1)) := by
  let μ := Cover11.translated 0
  have hμ : μ ≠ 0 := Cover11.translated_ne _
  have hz : 0 < Unified.Local17.Physical.moment μ 1 := moment_pos ⟨μ,hμ⟩ one_pos
  let L := max (Unified.Local17.Physical.moment μ 128) (Unified.Local17.Physical.moment μ 1)⁻¹
  have hL : 0 < L := (inv_pos.mpr hz).trans_le (le_max_right _ _)
  have mem : μ ∈ lateBox L :=
    ⟨le_max_left _ _,inv_le_of_inv_le₀ hz (le_max_right _ _)⟩
  obtain ⟨d,hd,low,_⟩ := ZoomHits.many_lower actual 1 le_rfl L hL ⟨μ,mem⟩
  have pos : 0 < (K 1 μ (unitMany 1)).toReal := hd.trans_le (low μ mem)
  have eq : P (X 1 ⁻¹' unitMany 1) = K 1 μ (unitMany 1) := by
    rw [← Measure.map_apply (show Measurable (X 1) from hX.1.adapted.measurable)
      (show MeasurableSet (unitMany 1) from many_unit_borel 1), hX.2.1 1]
  have hp : 0 < P (X 1 ⁻¹' unitMany 1) := by
    rw [eq]
    exact pos_of_ne_zero (fun e => pos.ne' (by rw [e,ENNReal.toReal_zero]))
  refine hp.trans_le (measure_mono ?_)
  intro ω h
  change ((1:ℕ):ℕ∞) ≤ (terminalBoundary X ω ∩ Ioo (-1) 1).encard at h
  rw [Nat.cast_one,Set.one_le_encard_iff_nonempty] at h
  obtain ⟨x,hx,h₁,h₂⟩ := h
  exact ⟨x,hx,h₁.le,h₂.le⟩

theorem strict_on_solution (actual : actualLaw.{v} K α γ)
    (hX : realizedHeat K α (Cover11.translated 0) P G X u)
    (ord : ∀ᵐ ω ∂P, StateOrder (fun t => X t ω))
    (hb : b ∈ Ioo (0:ℝ) 1) (hr : r ∈ Icc (Real.sqrt b) 1)
    (hm : 0 < M) (hc : 0 ≤ C)
    (off : ∀ μ ∉ box Y Z M, act (transition K (powerIndex α γ) b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (grow : ∀ n : ℕ, ∀ μ, (act (transition K (powerIndex α γ) b))^[n] V μ ≤ C * r^n * V μ) :
    Real.sqrt b < r := by
  letI : IsMarkovKernel (K 1) := ZoomAccess.actual_markov actual 1
  let F := past G hb.1 hb.2
  have hpast : ∀ i, F i = G (1-b^i).toNNReal := fun _ => rfl
  have he := terminal_no_jump hb hX.2.2.2 hX.1.cadlag ord
  have hv : ∀ j, PastVersion P F (many (terminalBoundary X) j) :=
    fun j => state_event hb.1 hb.2 hX.1.adapted hX.1.cadlag he (many_two_borel j)
  obtain ⟨D,hd,upper⟩ := ZoomHits.actual_upper actual
  have up : ∀ μ, HOne K μ ≤ D * lateV μ := fun μ => (upper μ).1
  obtain ⟨ha,visit⟩ := boundary_visits actual rfl hX hpast hb hm hc hd.le hr off grow up
  obtain ⟨c,hc',low⟩ := visits_lower actual hX hb hm
  obtain ⟨f,_,hf⟩ := hX.1.fixed 1 one_pos
  have reg : ∀ᵐ ω ∂P, X 1 ω ∈ Shift.regularMeasures := hf.mono fun ω h => ⟨f ω,h⟩
  have law : ∀ μ, heatRead K b μ :=
    fun μ => ((actual_states actual).1 μ).heat b ⟨hb.1,hb.2.le⟩
  have nn := (Real.sqrt_nonneg b).trans hr.1
  obtain ⟨meas,nn',one⟩ := Theory11.SpectralCover.outer_cell_hit_bound
    hX.1.adapted hX.2.2.1 hX.1.initial reg hb (actual_scaling actual) law
    hm hc hd.le nn off grow up
  exact strict_radius_of_visits (ι := Theory11.SpectralCover.OuterIndex b)
    (I := Theory11.SpectralCover.outerWindow b) hb hr ha hv hc' low
    (translated_hit actual hX) visit (Theory11.SpectralCover.outer_two_cover hb).2.2.1
    (Theory11.SpectralCover.outer_mesh14 hb) meas
    (expectation_bound meas nn nn' (Theory11.SpectralCover.outer_size hb) one)

/-- The arbitrary-kernel-universe formulation on the killed state space. -/
theorem strict_zoom_killed (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) (hr : r ∈ Icc (Real.sqrt b) 1)
    (hm : 0 < M) (hc : 0 ≤ C)
    (off : ∀ μ ∉ box Y Z M, act (transition K (powerIndex α γ) b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (grow : ∀ n : ℕ, ∀ μ, (act (transition K (powerIndex α γ) b))^[n] V μ ≤ C * r^n * V μ) :
    Real.sqrt b < r := by
  have hμ := Cover11.translated_ne 0
  rcases actual with ⟨hg,rfl,rfl,ex⟩ | ⟨a,hg,rfl,rfl,ex⟩
  · obtain ⟨S,mS,Q,pr,J,rc,cp,W,Ys,w,sol⟩ := ex _ hμ
    exact strict_on_solution (white_actual_law.{v} hg)
      (white_weak_heat hμ sol.weakSolution)
      ((sol.paths.gaussian rfl).mono fun _ h => continuous_order h) hb hr hm hc off grow
  · obtain ⟨S,mS,Q,pr,J,rc,cp,D,Ys,w,sol⟩ := ex _ hμ
    exact strict_on_solution (jump_actual_law.{v} (a := a) hg)
      (jump_weak_heat hμ sol.weakSolution)
      (marked_order sol.paths.cadlag sol.equation) hb hr hm hc off grow

/-- Q_b on all finite measures, arbitrary C and M. The off-box hypothesis
is the restriction of 1_{K_M^c} Q_b V <= b^(3/2) V. -/
theorem strict_zoom_radius (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) (hr : r ∈ Icc (Real.sqrt b) 1)
    (off : ∀ μ ∉ lateBox M, act (full K (powerIndex α γ) b) lateV μ ≤
      b ^ (3/2:ℝ) * lateV μ)
    (grow : ∀ n : ℕ, ∀ μ, (act (full K (powerIndex α γ) b))^[n] lateV μ ≤
      C * r^n * lateV μ) : Real.sqrt b < r := by
  have h0 := ((actual_states actual).1 0).heat b ⟨hb.1,hb.2.le⟩
  have hm : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  apply strict_zoom_killed actual hb hr hm (le_max_left 0 C)
  · intro μ hμ
    have ha : μ.val ∉ lateBox M := by
      intro mem
      have hp : 0 < M := (yp μ).trans_le mem.1
      exact hμ ⟨mem.1.trans (le_max_right _ _),
        (inv_anti₀ hp (le_max_right 1 M)).trans mem.2⟩
    have h := off μ.val ha
    rw [lateV,full_restored (f := V) hb.1 h0 (measurable_weight my mz (1/4) 8),
      restoreZero_val,restoreZero_val] at h
    exact h
  · intro n μ
    have h := grow n μ.val
    rw [lateV,full_iterate hb.1 h0,restoreZero_val,restoreZero_val] at h
    have nn := (Real.sqrt_nonneg b).trans hr.1
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 0 C) (pow_nonneg nn _))
      (weight_pos yp zn (1/4) 8 μ).le)

end SHEUnified.Group09

#check SHEUnified.Group09.terminal_no_jump
#print axioms SHEUnified.Group09.terminal_no_jump
#check SHEUnified.Group09.small_window_conditional
#print axioms SHEUnified.Group09.small_window_conditional
#check SHEUnified.Group09.visits_lower
#print axioms SHEUnified.Group09.visits_lower
#check SHEUnified.Group09.translated_hit
#print axioms SHEUnified.Group09.translated_hit
#check SHEUnified.Group09.strict_on_solution
#print axioms SHEUnified.Group09.strict_on_solution
#check SHEUnified.Group09.strict_zoom_killed
#print axioms SHEUnified.Group09.strict_zoom_killed
#check SHEUnified.Group09.strict_zoom_radius
#print axioms SHEUnified.Group09.strict_zoom_radius
end

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace SHEUnified.Group09
open Unified.Local17

/-- The equality case alone needs a uniform bound at the endpoint. -/
theorem strict_root_of_hits {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {z : E} [Nonempty {x : E // x ≠ z}] {Q : Kernel E E} {W : E → ℝ}
    {C D b K L : ℝ}
    (mv : Measurable W) (vz : W z = 0) (hv : ∀ x, x ≠ z → 0 < W x)
    (hc : 0 ≤ C) (hb : b ∈ Ioo (0 : ℝ) 1)
    (pv : ∀ x, (∫⁻ y, ENNReal.ofReal (W y) ∂Q x) ≤ ENNReal.ofReal (C * W x))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H : Set Ω} (hit : 0 < μ.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → E}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ K * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, μ.real (A n i) ≤ L * (act Q)^[n] W (x n i))
    (weights : ∀ n i, W (x n i) ≤ D)
    (endpoint : nonzeroRadius Q z W = Real.sqrt b →
      ∃ B : ℝ, ∀ n : ℕ, ∀ y, (act Q)^[n] W y ≤ B * nonzeroRadius Q z W ^ n * W y)
    (exclude : ∀ B : ℝ, (∀ n : ℕ, ∀ y, (act Q)^[n] W y ≤ B * Real.sqrt b ^ n * W y) → False) :
    Tendsto (fun n : ℕ => nonzeroNorm z W ((act Q)^[n] W) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 (nonzeroRadius Q z W)) ∧ Real.sqrt b < nonzeroRadius Q z W := by
  have lo := radius_hit (x := x) (A := A) mv vz hv hb pv hit cover num events weights
  rw [← Real.sqrt_eq_rpow] at lo
  refine ⟨nonzeroRadius_tendsto mv vz hv hc pv, lt_of_le_of_ne lo ?_⟩
  intro eq
  obtain ⟨B,h⟩ := endpoint eq.symm
  rw [← eq] at h
  exact exclude B h

end SHEUnified.Group09
#check SHEUnified.Group09.strict_root_of_hits
#print axioms SHEUnified.Group09.strict_root_of_hits
end

open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical
open Unified.Theory14.StrictVisits Unified.Local18.Jumps
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.Group09
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : Law} {α γ b M : ℝ}

/-- This estimate precedes any growth bound. In particular it still holds
when the normalized iterates are unbounded. -/
theorem actual_grid_hit (actual : actualLaw.{v} K α γ)
    (hX : realizedHeat K α (Cover11.translated 0) P G X u)
    (hb : b ∈ Ioo (0:ℝ) 1) {D : ℝ} (hd : 0 ≤ D)
    (upper : ∀ μ, HOne K μ ≤ D * lateV μ)
    (iv : ∀ n : ℕ, ∀ μ, Integrable
      ((act (full K (powerIndex α γ) b))^[n] lateV) (full K (powerIndex α γ) b μ))
    (n : ℕ) (j : Fin (Cover11.number b n)) :
    P.real (Cover11.hit (terminalBoundary X) (Cover11.window b n j)) ≤
      D * (act (full K (powerIndex α γ) b))^[n] lateV
        (Cover11.translated (Cover11.center b n j)) := by
  letI : IsMarkovKernel (K 1) := ZoomAccess.actual_markov actual 1
  let F := past G hb.1 hb.2
  let x := Cover11.center b n j
  let k := powerIndex α γ
  have hp : ∀ i, F i = G (1-b^i).toNNReal := fun _ => rfl
  have sc := actual_scaling actual
  have chain := centered_chain hb sc hX.1.adapted hX.2.2.1 hp hX.1.initial x
  have bound : CellBound P F (levels k b X x) n
      (Cover11.hit (terminalBoundary X) (Cover11.window b n j)) D := by
    intro A ha
    rw [centered_terminal hb sc hX.1.adapted hX.2.2.1 hp unitBoundary_meas n x
        (terminal_readout hX hb.1 k n j) ha,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [← ENNReal.ofReal_mul hd]
    have h := ENNReal.ofReal_le_ofReal (upper (levels k b X x n ω))
    rwa [HOne, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  have h := bound univ MeasurableSet.univ
  have e := chain_start chain iv n 0
  rw [Nat.add_zero,Function.iterate_zero_apply] at e
  rw [univ_inter,Measure.restrict_univ,e,← ENNReal.ofReal_mul hd] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hd (iterate_nonneg lateV_nonneg n _)))

/-- Separate the root limit from endpoint power boundedness. -/
def endpointGrowth (Q : Kernel FM FM) (b : ℝ) : Prop :=
  nonzeroRadius Q 0 lateV = Real.sqrt b →
    ∃ B : ℝ, ∀ n : ℕ, ∀ μ, (act Q)^[n] lateV μ ≤ B * nonzeroRadius Q 0 lateV ^ n * lateV μ

def strictLimit (Q : Kernel FM FM) (b : ℝ) : Prop :=
  Tendsto (fun n : ℕ => nonzeroNorm 0 lateV ((act Q)^[n] lateV) ^ ((n : ℝ)⁻¹))
    atTop (𝓝 (nonzeroRadius Q 0 lateV)) ∧ Real.sqrt b < nonzeroRadius Q 0 lateV

theorem strict_actual_solution (actual : actualLaw.{v} K α γ)
    (hX : realizedHeat K α (Cover11.translated 0) P G X u)
    (ord : ∀ᵐ ω ∂P, StateOrder (fun t => X t ω))
    (hb : b ∈ Ioo (0:ℝ) 1)
    (off : ∀ μ ∉ lateBox M, act (full K (powerIndex α γ) b) lateV μ ≤
      b ^ (3/2:ℝ) * lateV μ)
    (endpoint : endpointGrowth (full K (powerIndex α γ) b) b) :
    strictLimit (full K (powerIndex α γ) b) b := by
  letI : Nonempty State := inhabited_state
  let k := powerIndex α γ
  have law : ∀ μ, heatRead K b μ :=
    fun μ => ((actual_states actual).1 μ).heat b ⟨hb.1,hb.2.le⟩
  have hm : 0 < max 1 M := one_pos.trans_le (le_max_left _ _)
  have hq := (Real.rpow_pos_of_pos hb.1 (3/2:ℝ)).le
  have killed : ∀ μ ∉ box Y Z (max 1 M), act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ := by
    intro μ hμ
    have ha : μ.val ∉ lateBox M := by
      intro mem
      have hp : 0 < M := (yp μ).trans_le mem.1
      exact hμ ⟨mem.1.trans (le_max_right _ _),
        (inv_anti₀ hp (le_max_right 1 M)).trans mem.2⟩
    have h := off μ.val ha
    rw [lateV,full_restored (f := V) hb.1 (law 0) (measurable_weight my mz (1/4) 8),
      restoreZero_val,restoreZero_val] at h
    exact h
  have iv := late_integrable hb law hm hq killed
  obtain ⟨_,B,hB,step⟩ := drift_step hb law hm hq killed
  have pv (μ : FM) : (∫⁻ ν, ENNReal.ofReal (lateV ν) ∂full K k b μ) ≤
      ENNReal.ofReal (B * lateV μ) := by
    have i0 : Integrable lateV (full K k b μ) := iv 0 μ
    rw [← ofReal_integral_eq_lintegral_ofReal i0 (ae_of_all _ lateV_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    change act (full K k b) lateV μ ≤ _
    rw [lateV,full_restored (f := V) hb.1 (law 0) (measurable_weight my mz (1/4) 8)]
    by_cases h : μ = 0
    · simp [h]
    let y : State := ⟨μ,h⟩
    change restoreZero 0 (act (transition K k b) V) y.val ≤ B * restoreZero 0 V y.val
    rw [restoreZero_val,restoreZero_val]
    exact step y
  have pos : 0 < P.real (Cover11.hit (terminalBoundary X) (Icc (-1) 1)) :=
    ENNReal.toReal_pos (translated_hit actual hX).ne' (measure_ne_top _ _)
  have hp (μ : FM) (h : μ ≠ 0) : 0 < lateV μ :=
    (weight_pos yp zn (1/4) 8 ⟨μ,h⟩).trans_eq (restoreZero_val V ⟨μ,h⟩).symm
  obtain ⟨D,hd,upper⟩ := ZoomHits.actual_upper actual
  refine strict_root_of_hits
    (A := fun n j => Cover11.hit (terminalBoundary X) (Cover11.window b n j))
    (x := fun n j => Cover11.translated (Cover11.center b n j))
    (N := Cover11.number b) (D := heatKernel 128 0 ^ (1/4:ℝ))
    lateV_meas (restoreZero_zero V) hp hB hb pv pos
    (Cover11.cover hb.1 (terminalBoundary X)) (Cover11.num hb)
    (actual_grid_hit actual hX hb hd.le (fun μ => (upper μ).1) iv)
    (fun n j => Cover11.translated_weight (Cover11.center b n j)) endpoint ?_
  intro C grow
  have hr : Real.sqrt b ∈ Icc (Real.sqrt b) 1 :=
    ⟨le_rfl,Real.sqrt_le_one.mpr hb.2.le⟩
  apply (lt_irrefl (Real.sqrt b))
  apply strict_on_solution actual hX ord hb hr hm (le_max_left 0 C) killed
  intro n μ
  have h := grow n μ.val
  rw [lateV,full_iterate hb.1 (law 0),restoreZero_val,restoreZero_val] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 0 C) (pow_nonneg (Real.sqrt_nonneg b) n))
    (weight_pos yp zn (1/4) 8 μ).le)

theorem strict_actual_root (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1)
    (off : ∀ μ ∉ lateBox M, act (full K (powerIndex α γ) b) lateV μ ≤
      b ^ (3/2:ℝ) * lateV μ)
    (endpoint : endpointGrowth (full K (powerIndex α γ) b) b) :
    strictLimit (full K (powerIndex α γ) b) b := by
  have hμ := Cover11.translated_ne 0
  rcases actual with ⟨hg,rfl,rfl,ex⟩ | ⟨a,hg,rfl,rfl,ex⟩
  · obtain ⟨S,mS,Q,pr,J,rc,cp,W,Ys,w,sol⟩ := ex _ hμ
    exact strict_actual_solution (white_actual_law.{v} hg)
      (white_weak_heat hμ sol.weakSolution)
      ((sol.paths.gaussian rfl).mono fun _ h => continuous_order h) hb off endpoint
  · obtain ⟨S,mS,Q,pr,J,rc,cp,D,Ys,w,sol⟩ := ex _ hμ
    exact strict_actual_solution (jump_actual_law.{v} (a := a) hg)
      (jump_weak_heat hμ sol.weakSolution)
      (marked_order sol.paths.cadlag sol.equation) hb off endpoint

end SHEUnified.Group09
#check SHEUnified.Group09.actual_grid_hit
#print axioms SHEUnified.Group09.actual_grid_hit
#check SHEUnified.Group09.strict_actual_solution
#print axioms SHEUnified.Group09.strict_actual_solution
#check SHEUnified.Group09.strict_actual_root
#print axioms SHEUnified.Group09.strict_actual_root
end
