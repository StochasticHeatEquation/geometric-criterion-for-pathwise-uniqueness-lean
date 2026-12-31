import Unified.Local16.StrongMove
import Unified.Local16.StrongEventActual
import Unified.Theory15.MildAfterCutActual

/- Scalar transport of B52. Positive event conditioning is always at
time zero of the shifted filtration. No single-state disintegration of
the original sample space is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance ProbesActual_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

open ClockRoot SheTheorem Gaussian Stable
attribute [local irreducible] SheTheorem.localIntegral
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Theory15
attribute [local irreducible] AfterCut.observe
open Shift (conditioned conditionedFiltration conditioned_preserving conditioned_ae
  conditionWhite conditionPRM)
open scoped Unified.Conv Unified.Theory15.AfterCut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {b : Fixed a} {μ : State} {u : Paths.Field Ω}
    {X : Paths.Process Ω} {d : Driver P F a}
    {δ : Index} {ξ : Ω → State} {B : Set Ω}

theorem moved_readable (x : SchemePath d b.scheme γ μ X u) (r : ℝ≥0) :
    Readable P (Shift.filtration (τ:=fun _ => r) (at_stop F r)) (X r) (fun t => u (r+t)) := by
  have hd := (path_equation x).2.1
  have hp : Shift.RandomPaths P F a (fun _ => μ) X u :=
    ⟨hd.adapted,hd.initial,hd.cadlag,hd.gaussian,hd.predictable,hd.leftDensity⟩
  have h := hp.restart (τ:=fun _ => r) (at_stop F r)
  exact ⟨h.initial_measurable,h.predictable,fun T => (moved_bounds x r T).1,
    fun T => (moved_bounds x r T).2⟩

private theorem white_shift_probe {W : WhiteNoise P F} (r T : ℝ≥0)
    {H K : ℝ≥0 → Ω → ℝ → ℝ} {E : Ω → ℝ}
    (p : PredictableField F H) (l : LocallySquareIntegrable P H)
    (e : ∀ᵐ w ∂P, E w = Real.sqrt 2 * (localIntegral W p l (r+T) w - localIntegral W p l r w))
    (hK : K = fun s w => H (r+s) w) :
    ∃ (k : PredictableField (Shift.filtration (τ:=fun _ => r) (at_stop F r)) K)
      (c : LocallySquareIntegrable P K),
      ∀ᵐ w ∂P, E w = Real.sqrt 2 * localIntegral
        (Shift.randomWhite W (τ:=fun _ => r) (at_stop F r)) k c T w := by
  subst K
  refine ⟨Shift.realField (τ:=fun _ => r) (at_stop F r) p,Shift.local_shift (fun _ => r) l,?_⟩
  filter_upwards [e,Shift.walsh_shift W (τ:=fun _ => r) (at_stop F r) p l] with w hw hh
  exact hw.trans (congrArg (Real.sqrt 2 * ·) (hh T).symm)

theorem white_probes {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u) (r : ℝ≥0) :
    WalshProbe (Shift.randomWhite W (τ:=fun _ => r) (at_stop F r)) b γ (X r)
      (fun t => u (r+t)) := by
  intro T G
  have q : SchemePath (.white W) b.scheme γ μ X u := x
  obtain ⟨M,j,_⟩ := mild_on_short q r T
  have he := moved_pair (b:=b) q r T j G
  obtain ⟨_,_,j⟩ := j
  have hs := j.scalarize (AfterCut.observe r (r+T) (move r G))
  rw [AfterCut.scalar] at hs
  obtain ⟨p,l,e⟩ := hs
  let H := integrand 1 (amplitude b.scheme γ u)
    (AfterCut.after r ((move r G).potential (r+T)))
  have hH : integrand 1 (amplitude b.scheme γ (fun t => u (r+t))) (G.potential T) =
      fun s w => H (r+s) w := by
    funext s w y
    simp only [H,integrand,move_potential,amplitude]
  have hE : ∀ᵐ w ∂P, obsErr T G (X r) (fun t => u (r+t)) w =
      Real.sqrt 2 * (localIntegral W p l (r+T) w - localIntegral W p l r w) := by
    filter_upwards [he,e,j.zero] with w hw hm hz
    rw [hw,mul_sub,← hm (r+T),← hm r,hz r le_rfl,inner_zero_right,sub_zero]
  exact white_shift_probe (W:=W) r T (H:=H)
    (K:=integrand 1 (amplitude b.scheme γ (fun t => u (r+t))) (G.potential T))
    (E:=obsErr T G (X r) (fun t => u (r+t))) p l hE hH

theorem marked_probes {D : MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u) (r : ℝ≥0) :
    JumpProbe (Shift.randomPRM D (τ:=fun _ => r) (at_stop F r)) b γ (X r)
      (fun t => u (r+t)) := by
  intro T G
  have q : SchemePath (.marked D) b.scheme γ μ X u := x
  obtain ⟨M,j,_⟩ := mild_on_short q r T
  have he := moved_pair (b:=b) q r T j G
  change Tail.Jump (AfterCut.basis r (r+T)) D
    (AfterCut.H r (r+T) (amplitude b.scheme γ u)) r (r+T) univ M at j
  have hs := j.scalarize (AfterCut.pred (amplitude_pred b.scheme γ x.data.predictable) r (r+T))
    MeasurableSet.univ
    (AfterCut.clock (zero_lt_one.trans δ.property.1) r
      (Conv.RootPath.stable_clock ((path_equation q).1 : MarkedEquation D b.scheme γ μ X u) (r+T)))
    (AfterCut.observe r (r+T) (move r G))
  rw [AfterCut.scalar_marked] at hs
  let H := timeMarkField 1 (amplitude b.scheme γ u)
    (AfterCut.after r ((move r G).potential (r+T)))
  have hH : timeMarkField 1 (amplitude b.scheme γ (fun t => u (r+t))) (G.potential T) =
      Shift.shifted (fun _ => r) H := by
    funext z
    rcases z with ⟨w,t,y,mk⟩
    change G.potential T (t,y) * _ * _ =
      AfterCut.after r ((move r G).potential (r+T)) (r+t,y) * _ * _
    rw [move_potential]
    rfl
  rw [hH]
  refine ⟨_,Shift.jump_shift (τ:=fun _ => r) (at_stop F r) hs,?_⟩
  filter_upwards [he,j.zero] with w hw hz
  rw [hw,hz r le_rfl,inner_zero_right,sub_zero]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem conditioned_integral {g : Ω → ℝ≥0∞} (hg : Measurable g)
    (hb : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    (∫⁻ w, g w.val ∂conditioned hb hp) = (P B)⁻¹ * ∫⁻ w in B, g w ∂P := by
  calc
    _ = ∫⁻ w, g w ∂(ProbabilityTheory.cond P B) :=
      (conditioned_preserving hb hp).lintegral_comp hg
    _ = _ := by rw [ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem Readable.condition (h : Readable P F ξ u) (hb : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    Readable (conditioned hb hp) (conditionedFiltration hb) (fun w => ξ w.val)
      (fun t w => u t w.val) := by
  refine ⟨h.past.comp (Shift.conditioned_subtype hb 0),
    Measurable.comp h.pred (Shift.Condition.pred_prod hb),?_,
    fun T => conditioned_ae hb hp (h.localOne T)⟩
  intro T
  have hm : Measurable (fun w => eLpNorm (realField u w) 2 (Clock.spaceTime T)) := by
    simp_rw [norm_two h.pred]
    exact ((accrued_past h.pred 2 T).mono (F.le T) le_rfl).pow_const _
  apply ne_of_eq_of_ne (conditioned_integral hm hb hp)
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hp)
    (ne_top_of_le_ne_top (h.finite T) (lintegral_mono' Measure.restrict_le_self le_rfl))

private theorem white_condition_probe {W : WhiteNoise P F}
    (hb : MeasurableSet[F 0] B) (hp : P B ≠ 0)
    {H : ℝ≥0 → Ω → ℝ → ℝ} {K : ℝ≥0 → B → ℝ → ℝ} {E : Ω → ℝ} {T : ℝ≥0}
    (a : PredictableField F H) (c : LocallySquareIntegrable P H)
    (e : ∀ᵐ w ∂P, E w = Real.sqrt 2 * localIntegral W a c T w)
    (hK : K = fun t w => H t w.val) :
    ∃ (k : PredictableField (conditionedFiltration hb) K)
      (l : LocallySquareIntegrable (conditioned hb hp) K),
      ∀ᵐ w ∂conditioned hb hp, E w.val =
        Real.sqrt 2 * localIntegral (conditionWhite W hb hp) k l T w := by
  subst K
  refine ⟨Shift.Condition.white_pred hb a,Shift.Condition.white_local hb hp c,?_⟩
  filter_upwards [conditioned_ae hb hp e,Shift.Condition.compare_local W hb hp a c]
    with w hw he using hw.trans (congrArg (Real.sqrt 2 * ·) (he T))

theorem WalshProbe.condition {W : WhiteNoise P F} {b : Fixed 2}
    (h : WalshProbe W b γ ξ u) (hb : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    WalshProbe (conditionWhite W hb hp) b γ (fun w => ξ w.val) (fun t w => u t w.val) := by
  intro T A
  obtain ⟨a,c,e⟩ := h T A
  exact white_condition_probe (W:=W) hb hp
    (H:=integrand 1 (amplitude b.scheme γ u) (A.potential T))
    (K:=integrand 1 (amplitude b.scheme γ (fun t w => u t w.val)) (A.potential T))
    (E:=obsErr T A ξ u) (T:=T) a c e rfl

theorem JumpProbe.condition {D : MarkedPRM δ P F} {b : Fixed δ.val}
    (h : JumpProbe D b γ ξ u) (hb : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    JumpProbe (conditionPRM D hb hp) b γ (fun w => ξ w.val) (fun t w => u t w.val) := by
  intro T A
  obtain ⟨I,hI,e⟩ := h T A
  exact ⟨fun t w => I t w.val,Shift.condition_compensated hI hb hp,conditioned_ae hb hp e⟩

end Unified.Local16.Strong

#check @Unified.Local16.Strong.moved_readable
#print axioms Unified.Local16.Strong.moved_readable
#check @Unified.Local16.Strong.white_probes
#print axioms Unified.Local16.Strong.white_probes
#check @Unified.Local16.Strong.marked_probes
#print axioms Unified.Local16.Strong.marked_probes
#check @Unified.Local16.Strong.conditioned_integral
#print axioms Unified.Local16.Strong.conditioned_integral
#check @Unified.Local16.Strong.Readable.condition
#print axioms Unified.Local16.Strong.Readable.condition
#check @Unified.Local16.Strong.WalshProbe.condition
#print axioms Unified.Local16.Strong.WalshProbe.condition
#check @Unified.Local16.Strong.JumpProbe.condition
#print axioms Unified.Local16.Strong.JumpProbe.condition
