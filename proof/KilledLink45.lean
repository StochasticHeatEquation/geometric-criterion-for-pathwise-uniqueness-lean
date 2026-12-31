import KilledRegular45
import KilledReadings45
import L44.Expand

/-! Direct optional integration with the independently staged L44 sources.
The L44 plan need not prescribe an open section at zero or constrain the
graph after T. The extension below does not change any positive time up to
T, and preserves the survival event from the actual starting measure. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45}

structure CalendarOf45 (A : Calendar45) (G : Set (ℝ≥0 × ℝ)) (r : List Stage)
    (T : ℝ≥0) : Prop where
  initial : ∀ x, ((0:ℝ≥0),x) ∈ G → ((0:ℝ≥0),x) ∈ A.graph
  positive : 0 < T → ∀ q : ℝ≥0, 0 < q → ∀ x, (q,x) ∈ A.graph ↔ (min q T,x) ∈ G
  pieces : ∀ z ∈ r, A.Flat z.cut z.last (openInterval z.domain)

theorem Plan.empty45 (p : Plan G r T) (h : T = 0) : r = [] := by
  cases p with
  | start => rfl
  | @next r z _ hz _ =>
    exact ((show 0 < z.last from hz.trans_le le_add_self).ne h.symm).elim

theorem Plan.calendar45 (hp : Plan G r T) : ∃ A, CalendarOf45 A G r T := by
  induction hp with
  | start =>
    -- At zero there are no positive times to read. Only the starting
    -- section matters, and no openness at that section is assumed.
    exact ⟨Calendar45.fixed whole,fun _ _ => trivial,
      fun h => (lt_irrefl _ h).elim,by simp⟩
  | @next r z plan hz fit ih =>
    let V := openInterval z.domain
    have hlast : 0 < z.last := hz.trans_le le_add_self
    by_cases h0 : z.cut = 0
    · have hr := plan.empty45 h0
      refine ⟨Calendar45.fixed V,?_,?_,?_⟩
      · intro x hx
        exact fit.left _ (by simpa only [h0] using hx)
      · intro _ q hq x
        have he : min q z.last ∈ Ioc z.cut z.last :=
          ⟨by rw [h0]; exact lt_min hq hlast,min_le_right _ _⟩
        exact (fit.inside _ he x).symm
      intro j hj
      have he : j = z := by simpa [hr] using hj
      subst j
      rw [h0]
      exact fixed_flat45 V z.last
    have hc : 0 < z.cut := pos_of_ne_zero h0
    obtain ⟨B,hB⟩ := ih
    have same (q) (h : q ≤ z.cut) (x) : (q,x) ∈ (B.enlarge z.cut V).graph ↔
        (q,x) ∈ B.graph := ⟨fun e => e.elim id (fun h' => (h.not_gt h'.1).elim),Or.inl⟩
    have laterSection (q) (h : z.cut < q) (x) : (q,x) ∈ (B.enlarge z.cut V).graph ↔ x ∈ V.V := by
      refine ⟨fun e => e.elim (fun he => fit.left _ ?_) (fun h' => h'.2),fun he => Or.inr ⟨h,he⟩⟩
      simpa only [min_eq_right h.le] using (hB.positive hc q (hc.trans h) x).mp he
    refine ⟨B.enlarge z.cut V,fun x hx => Or.inl (hB.initial x hx),?_,?_⟩
    · intro _ q hq x
      rcases le_or_gt q z.cut with h|h
      · rw [same q h x,hB.positive hc q hq x,min_eq_left h,
          min_eq_left (h.trans (show z.cut ≤ z.last from le_self_add))]
      exact (laterSection q h x).trans (fit.inside _ ⟨lt_min h
        (show z.cut < z.last from lt_add_of_pos_right _ hz),min_le_right _ _⟩ x).symm
    intro j hj
    rcases List.mem_cons.mp hj with hj|hj
    · subst j
      refine ⟨fun x hx => fit.left _ ?_,fun q hq x => laterSection q hq.1 x⟩
      simpa only [min_self] using (hB.positive hc z.cut hc x).mp ((same _ le_rfl _).mp hx)
    have hj' := plan.le hj
    have hj'' := hB.pieces j hj
    exact ⟨fun x hx => hj''.left x ((same _ (le_self_add.trans hj') _).mp hx),
      fun q hq x => (same _ (hq.2.trans hj') _).trans (hj''.inside _ hq x)⟩

theorem CalendarOf45.agrees (g : CalendarOf45 A G r T) {q : ℝ≥0}
    (h : 0 < q) (hq : q ≤ T) (x : ℝ) : (q,x) ∈ A.graph ↔ (q,x) ∈ G := by
  simpa only [min_eq_left hq] using g.positive (h.trans_le hq) q h x

theorem CalendarOf45.survives (g : CalendarOf45 A G r T) (hs : s ≤ T)
    {x : ℝ} (hx : ((0:ℝ≥0),x) ∈ G) :
    Wiener.real {w : Traj | ∀ q ≤ s, (q,x+w q) ∈ A.graph} =
      Wiener.real {w : Traj | ∀ q ≤ s, (q,x+w q) ∈ G} := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [Wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw
  change w 0 = 0 at hw
  change (∀ q ≤ s, (q,x+w q) ∈ A.graph) ↔ (∀ q ≤ s, (q,x+w q) ∈ G)
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  rcases eq_or_lt_of_le (show 0 ≤ q from bot_le) with h|h
  · subst q
    rw [hw,add_zero]
    exact iff_of_true (g.initial x hx) hx
  exact g.agrees h (hq.trans hs) _

theorem Step.physical45 (h : Step D z.cut z.last z.domain U c u X)
    (hc : Multiplier F U c L) :
    Step45 P (stable45 D) c u X z.cut z.last (openInterval z.domain) := by
  intro t ht φ hm hb
  obtain ⟨J,hj,he⟩ := h t ht φ hm 1 hb
  let f := (openInterval z.domain).test Wiener t φ
  have eq : absoluteMark z.cut t U c u f =
      Local16.driver (fun ω q y => segment45 z.cut t c u f q ω y) := by
    rw [absoluteMark,Unified.Theory10.weighted,driver45 hc.supp]
    funext p
    by_cases hq : z.cut < p.2.1
    · have hq' : 0 < p.2.1 := lt_of_le_of_lt bot_le hq
      simp [Stable.futureSet,indicator,hq,hq',Local16.driver,segment45,integrand45]
    simp [Stable.futureSet,indicator,hq,Local16.driver,segment45]
  refine ⟨J,?_,he⟩
  change Compensated D (absoluteMark z.cut t U c u f) J at hj
  rw [eq] at hj
  exact hj

theorem Plan.stages45 (hp : Plan G r T)
    (h : ∀ z ∈ r, Step D z.cut z.last z.domain U c u X)
    (hf : ∀ z ∈ r, A.Flat z.cut z.last (openInterval z.domain))
    (hc : Multiplier F U c L) : Stages45 P A (stable45 D) c u X T := by
  induction hp with
  | start => exact .start
  | @next r z hp _ _ ih =>
    exact .next (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      (fun j hj => hf j (List.mem_cons_of_mem _ hj))) le_self_add
      (hf z List.mem_cons_self) (Step.physical45 (z := z) (h z List.mem_cons_self) hc)

theorem Run.assemble45 (g : Run D G r T U c u v ξ X Y) (hp : Plan G r T)
    (hc : Multiplier F U c L) (hA : CalendarOf45 A G r T) :
    Assembled45 P F A (stable45 D) T c u ξ X := by
  refine ⟨g.known,g.adapted,EventuallyEq.of_eq g.starts,?_,
    hp.stages45 (fun j hj => (g.segments j hj).equation) hA.pieces hc⟩
  intro q hq
  filter_upwards [g.supported q hq] with ω hw
  filter_upwards [hw] with x hx
  rcases eq_or_lt_of_le (show 0 ≤ q from bot_le) with h|h
  · subst q
    exact hA.initial x hx
  exact (hA.agrees h hq x).mpr hx

theorem Whole.of_evolution45 (h : StableEvolution D none T c v ξ .empty Y)
    (hc : Multiplier F U c L) (h0 : Y 0 =ᵐ[P] ξ) :
    Whole D T U c v Y := by
  obtain ⟨hf,hr⟩ := whole_read45 h hc h0
  exact ⟨hf,fun s _ hs => hr s hs⟩

theorem Whole.of_zero_density45 (d : Density F P T 0)
    (h : StableEvolution D none T c v ξ (originalSources (.density .empty 0 d)) Y)
    (hc : Multiplier F U c L) (h0 : Y 0 =ᵐ[P] ξ) : Whole D T U c v Y := by
  obtain ⟨hf,hr⟩ := whole_zero_density45 d h hc h0
  exact ⟨hf,fun s _ hs => hr s hs⟩

variable [F.IsComplete P] [F.IsRightContinuous]

/-- This statement records the actual L44 graph at all deterministic
times, including zero. No openness, domination process with right limits,
or supplementary moment is imposed on the full field. -/
def Result45 (D : MarkedPRM a P F) (G : Set (ℝ≥0 × ℝ)) (r : List Stage)
    (T : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ) (ξ : Law Ω) (X : ℝ≥0 → Law Ω) : Prop :=
  ∃ A, CalendarOf45 A G r T ∧ Assembled45 P F A (stable45 D) T c u ξ X ∧
    Regular45 P F A (stable45 D) T c u ξ X ∧
    (∀ t ≤ T, ∀ s ω y, (s,y) ∉ G → integrand45 t c u (A.weight t) s ω y = 0) ∧
    ∀ t ≤ T, P[RegularizedBounds.mass X t | F 0] =ᵐ[P] fun ω =>
      ∫ x, Wiener.real {w : Traj | ∀ q ≤ t, (q,x+w q) ∈ G} ∂(ξ ω).toMeasure

theorem Run.regular45 (g : Run D G r T U c u v ξ X Y) (hp : Plan G r T)
    (hc : Multiplier F U c L) (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hr : Root45 P a.val T c v) : Result45 D G r T c u ξ X := by
  obtain ⟨A,hA⟩ := hp.calendar45
  have ag := g.assemble45 hp hc hA
  have rr := stable_regular45 ag hc.pred g.pred hi (v := v) g.fields hr
  refine ⟨A,hA,ag,rr,?_,?_⟩
  · intro t ht s ω y hy
    by_cases h : s ∈ Ioc 0 t
    · exact rr.supported t s ω y (mt (hA.agrees h.1 (h.2.trans ht) y).mp hy)
    simp [integrand45,h]
  intro t ht
  have hzero := g.supported 0 bot_le
  rw [g.starts] at hzero
  refine (rr.survival t ht).trans ?_
  filter_upwards [hzero] with ω hw
  exact integral_congr_ae (hw.mono fun x hx => hA.survives ht hx)

theorem expanded45 (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (hc : Multiplier F U c L) (hp : Plan G r T) (hx : Measurable[F 0] ξ)
    (hy : Adapted F Y) (h0 : under P ξ (Y 0))
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0:ℝ≥0),x) ∈ G)
    (inputs : ∀ z ∈ r, RestartData D z U c v Y)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hr : Root45 P a.val T c v) :
    ∃ u X, Run D G r T U c u v ξ X Y ∧ Result45 D G r T c u ξ X := by
  obtain ⟨u,X,g⟩ := killed_jump_expanded_realization D hu hb hc hp hx hy h0 hs inputs
  exact ⟨u,X,g,g.regular45 hp hc hi hr⟩

end Unified.DotTakeover.L44
