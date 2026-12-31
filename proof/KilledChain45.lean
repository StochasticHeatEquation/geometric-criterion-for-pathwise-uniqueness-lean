import KilledPhysical45
import KilledSurvival45

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10.Window
open Unified.Theory07.Killing (Wiener)
open Unified.Stable (Index MarkedPRM Compensated)
open RegularizedBounds (mass)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F} {W : WhiteNoise P F}
    {T l t s r : ℝ≥0} {V : Window} {A : Calendar45} {R : Noise45 Ω}
    {ξ : Ω → FiniteMeasure ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ}
    {X : ℝ≥0 → Ω → FiniteMeasure ℝ} {J : ℝ≥0 → Ω → ℝ}

/-- One absolute-time, source-free equation. The same field is read
on the whole horizon, with the preceding endpoint at the left cut. -/
def Step45 (P : Measure Ω) (R : Noise45 Ω) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (l r : ℝ≥0) (V : Window) : Prop :=
  ∀ s ∈ Ioc l r, ∀ φ : ℝ → ℝ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
    ∃ I, R (segment45 l s c u (V.test Wiener s φ)) I ∧
      ∀ᵐ ω ∂P, evaluate (X s) φ ω = massRead (V.test Wiener s φ) l (X l ω) + I s ω

inductive Stages45 (P : Measure Ω) (A : Calendar45) (R : Noise45 Ω)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → Ω → FiniteMeasure ℝ) : ℝ≥0 → Prop where
  | start : Stages45 P A R c u X 0
  | next {l r : ℝ≥0} {V : Window} :
      Stages45 P A R c u X l → l ≤ r → A.Flat l r V → Step45 P R c u X l r V →
      Stages45 P A R c u X r

structure Assembled45 (P : Measure Ω) (F : Filtration ℝ≥0 m) (A : Calendar45)
    (R : Noise45 Ω) (T : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ : Ω → FiniteMeasure ℝ) (X : ℝ≥0 → Ω → FiniteMeasure ℝ) : Prop where
  known : Measurable[F 0] ξ
  adapted : Adapted F X
  initial : X 0 =ᵐ[P] ξ
  support : ∀ s ≤ T, ∀ᵐ ω ∂P, ∀ᵐ x ∂(X s ω).toMeasure, (s,x) ∈ A.graph
  stages : Stages45 P A R c u X T

omit [IsProbabilityMeasure P] in
theorem Stages45.read (g : Stages45 P A R c u X r)
    (hloc : Local45 P R) (h0 : X 0 =ᵐ[P] ξ)
    (hS : ∀ s ≤ r, ∀ᵐ ω ∂P, ∀ᵐ x ∂(X s ω).toMeasure, (s,x) ∈ A.graph)
    (hj : R (integrand45 t c u (A.weight t)) J) (hz : J 0 =ᵐ[P] 0) :
    ∀ s ≤ r, s ≤ t → pair45 X (A.weight t) s =ᵐ[P] plus45 ξ (A.weight t) J s := by
  induction g with
  | start =>
    intro s hs _
    have e : s = 0 := le_bot_iff.mp hs
    subst s
    filter_upwards [h0,hz] with ω hw hn
    simp [pair45,plus45,startRead,hw,hn]
  | @next l r V prev hl hflat he ih =>
    have hpre := ih (fun p hp => hS p (hp.trans hl))
    intro s hs hst
    by_cases sl : s ≤ l
    · exact hpre s sl hst
    have ls := lt_of_not_ge sl
    have g' : A.Flat l s V :=
      ⟨hflat.left,fun q hq => hflat.inside q ⟨hq.1,hq.2.trans hs⟩⟩
    let φ := fun x => A.weight t (s,x)
    have hφ : Measurable φ := (A.weight_meas t).comp measurable_prodMk_left
    obtain ⟨I,hI,heq⟩ := he s ⟨ls,hs⟩ φ hφ (fun x => A.weight_bound t (s,x))
    have hinc : ∀ᵐ ω ∂P, I s ω = J s ω - J l ω := by
      apply hloc ls.le hj hI
      intro q ω y
      by_cases hq : q ∈ Ioc l s
      · have hq' : q ∈ Ioc 0 t := ⟨lt_of_le_of_lt bot_le hq.1,hq.2.trans hst⟩
        rw [segment45,ite_eq_left hq,ite_eq_left hq,integrand45,ite_eq_left hq']
        have e : V.test Wiener s φ (q,y) = A.weight t (q,y) :=
          A.flat_test g' hq.1.le hq.2 hst y (fun e => (hq.1.ne e.symm).elim)
        rw [e]
      rw [segment45,ite_eq_right hq,ite_eq_right hq]
    filter_upwards [hpre l le_rfl (ls.le.trans hst),heq,hinc,hS l hl] with ω hp eq ei hsupp
    have hstart : massRead (V.test Wiener s φ) l (X l ω) = pair45 X (A.weight t) l ω := by
      apply integral_congr_ae
      filter_upwards [hsupp] with x hx
      exact A.flat_test g' le_rfl ls.le hst x (fun _ => hx)
    change pair45 X (A.weight t) s ω = plus45 ξ (A.weight t) J s ω
    change pair45 X (A.weight t) s ω = _ at eq
    rw [eq,hstart,hp,ei,plus45,plus45]
    ring

theorem StaticJump45.step {U : Set ℝ}
    (g : StaticJump45 D V T U c u X)
    (hc : ∀ s ω y, y ∉ U → c s ω y = 0) (hT : r ≤ T) (l : ℝ≥0) :
    Step45 P (stable45 D) c u X l r V := by
  intro s hs φ hφ hb
  obtain ⟨I,hI,_,he⟩ := g l s hs.1.le (hs.2.trans hT) φ hφ 1 hb
  refine ⟨I,?_,he⟩
  have eq : (Stable.futureSet l univ).indicator (V.jumpRead45 s U c u φ) =
      Local16.driver (fun ω q y => segment45 l s c u (V.test Wiener s φ) q ω y) := by
    rw [jumpRead45,driver45 hc]
    funext z
    by_cases hz : l < z.2.1
    · have hq : 0 < z.2.1 := lt_of_le_of_lt bot_le hz
      simp [Stable.futureSet,indicator,hz,hq,Local16.driver,segment45,integrand45]
    simp [Stable.futureSet,indicator,hz,Local16.driver,segment45]
  rw [eq] at hI
  exact hI

theorem Assembled45.terminal (g : Assembled45 P F A R T c u ξ X)
    (hloc : Local45 P R) (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (ht : t ≤ T) (hj : R (integrand45 t c u (A.weight t)) J)
    (hM : Martingale J F P ∧ J 0 =ᵐ[P] 0 ∧ ∀ᵐ ω ∂P, IsCadlag (fun r => J r ω))
    : Terminal45 P F ξ X t (A.weight t) J := by
  have h := g.stages.read hloc g.initial g.support hj hM.2.1
  refine terminal45 g.known hi (A.weight_meas t) (A.weight_nonneg t) (A.weight_bound t)
    hM (fun s hs => h s (hs.trans ht) hs) ?_
  refine EventuallyEq.trans ?_ (h t ht le_rfl)
  filter_upwards [g.support t ht] with ω hw
  change ((X t ω).mass : ℝ) = _
  rw [← mass_eq45]
  exact integral_congr_ae (hw.mono fun x hx => (A.weight_now hx).symm)

/-- Precisely the noise, support, true martingale and conditional survival
readings used in the regularization argument. -/
structure Conclusion45 (P : Measure Ω) (F : Filtration ℝ≥0 m) (A : Calendar45)
    (R : Noise45 Ω) (T : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ : Ω → FiniteMeasure ℝ) (X : ℝ≥0 → Ω → FiniteMeasure ℝ) : Prop where
  massSuper : Supermartingale (stoppedMass45 X T) F P
  law : ∀ t ≤ T, ∃ J, R (integrand45 t c u (A.weight t)) J ∧
    Terminal45 P F ξ X t (A.weight t) J
  supported : ∀ t s ω y, (s,y) ∉ A.graph → integrand45 t c u (A.weight t) s ω y = 0
  survival : ∀ t ≤ T, P[mass X t | F 0] =ᵐ[P] fun ω =>
    ∫ x, Wiener.real {w : Traj | ∀ q ≤ t, (q,x+w q) ∈ A.graph} ∂(ξ ω).toMeasure

theorem Assembled45.conclude (g : Assembled45 P F A R T c u ξ X)
    (hloc : Local45 P R) (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hex : ∀ t ≤ T, ∃ J, R (integrand45 t c u (A.weight t)) J ∧
      Martingale J F P ∧ J 0 =ᵐ[P] 0 ∧ ∀ᵐ ω ∂P, IsCadlag (fun r => J r ω)) :
    Conclusion45 P F A R T c u ξ X := by
  have h (t : ℝ≥0) (ht : t ≤ T) :
      ∃ J, R (integrand45 t c u (A.weight t)) J ∧ Terminal45 P F ξ X t (A.weight t) J := by
    obtain ⟨J,hJ,hM⟩ := hex t ht
    exact ⟨J,hJ,g.terminal hloc hi ht hJ hM⟩
  refine ⟨super45 g.adapted (ξ := ξ) ?_,h,?_,?_⟩
  · intro t ht
    obtain ⟨J,_,hJ⟩ := h t ht
    exact ⟨_,J,hJ⟩
  · intro t s ω y hy
    simp [integrand45,A.weight_support t (s,y) hy]
  intro t ht
  obtain ⟨_,_,hJ⟩ := h t ht
  refine hJ.mean.trans (ae_of_all _ fun ω => ?_)
  apply integral_congr_ae
  filter_upwards with x
  simp only [Calendar45.weight,Calendar45.prob,Calendar45.stays,tsub_zero,zero_add,
    Measure.real]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem stable_killed45 (g : Assembled45 P F A (stable45 D) T c u ξ X)
    (p : PredictableField F c) (q : PredictableField F u)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (ho : Ordered45 P T u v) (hr : Root45 P a.val T c v) :
    Conclusion45 P F A (stable45 D) T c u ξ X :=
  g.conclude (stable_local45 D) hi fun t ht =>
    stable_exists45 D p q (A.weight_meas t) (A.weight_bound t) ht ho hr

theorem white_killed45 (g : Assembled45 P F A (WhiteRead45 W) T c u ξ X)
    (p : PredictableField F c) (q : PredictableField F u)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (ho : Ordered45 P T u v) (hr : Root45 P 2 T c v) :
    Conclusion45 P F A (WhiteRead45 W) T c u ξ X :=
  g.conclude (white_local45 W) hi fun t ht =>
    white_exists45 W p q (A.weight_meas t) (A.weight_bound t) ht ho hr

end Unified.Theory10.Window
