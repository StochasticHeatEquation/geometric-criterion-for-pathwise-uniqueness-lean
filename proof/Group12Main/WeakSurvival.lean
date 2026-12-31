import Group12Main.WeakTilt

/- There is a canonical gap martingale condition on an ordered pair.
   The choice of representatives for the marginal densities does not
   matter. The difference needs no separately postulated driver. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Resolve Unified.Local18 Unified.Local17.Physical
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Increment
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X U Z : Paths.Process Ω} {μ δ ν : FM}
    {x u v : Paths.Field Ω} {p : Parameters} {α γ : ℝ} {i : Option Stable.Index}


def GapEquation (w : OrderedWeakPair.{v} i γ ν δ) : Prop :=
  letI := w.m
  ∃ x u : Paths.Field w.Ω,
    Paths.PredictableField w.F.predictable x ∧
    Paths.PredictableField w.F.predictable u ∧
    Paths.RepresentsLeft w.P w.X x ∧ Paths.RepresentsLeft w.P w.U u ∧
    TiltEquation w.P w.F w.Z
      (excessField (orderedAlpha i * γ) u (gap x u)) (orderedAlpha i) (orderedAlpha i * γ)

theorem gap_representatives (w : OrderedWeakPair.{v} i γ ν δ) (e : GapEquation w) :
    letI := w.m
    ∀ x u : Paths.Field w.Ω,
      Paths.PredictableField w.F.predictable x →
      Paths.PredictableField w.F.predictable u →
      Paths.RepresentsLeft w.P w.X x → Paths.RepresentsLeft w.P w.U u →
      TiltEquation w.P w.F w.Z
        (excessField (orderedAlpha i * γ) u (gap x u)) (orderedAlpha i) (orderedAlpha i * γ) := by
  letI := w.m
  obtain ⟨_,_,hx,hu,rx,ru,he⟩ := e
  exact fun _ _ a b c d => gap_tilt_transfer hx hu rx ru a b c d he

theorem gap_tests (nz : ν ≠ 0) (nd : δ ≠ 0) (w : OrderedWeakPair.{v} i γ ν δ)
    (h : GapEquation w) (R : ℝ) {C : ℝ} (hc : 0 < C) :
    letI := w.m
    letI := w.pr
    ∃ u v : Paths.Field w.Ω,
      Paths.PathData w.P w.F (orderedAlpha i) ν w.U u ∧
      Paths.PathData w.P w.F (orderedAlpha i) δ w.Z v ∧
      ∀ a b : ℝ, b-a = 1 →
      clockTests w.P w.Z u v a b R (orderedAlpha i - orderedAlpha i*γ) (orderedAlpha i*γ) C := by
  letI := w.m
  letI := w.pr
  letI := w.ic
  letI := w.rc
  have lo := (w.lower.resolve_right (fun h => nz h.1)).2
  obtain ⟨p,x,pa,pj,upper⟩ := marginal_dynamics (sum_positive nd ν) w.upper
  obtain ⟨q,u,qa,_,lower⟩ := marginal_dynamics nz lo
  have xr := upper.paths
  have ur := lower.paths
  rw [pa] at xr
  rw [qa] at ur
  have v := gap_paths xr ur w.adapted w.split
  have vp := path_of_weak v (fixed_difference upper.fixed lower.fixed w.split)
  have up : Paths.PathData w.P w.F (orderedAlpha i) ν w.U u :=
    ⟨ur.adapted,ur.initial,ur.cadlag,ur.gaussian,ur.predictable,ur.leftDensity,lower.fixed⟩
  have he := gap_representatives w h x u xr.predictable ur.predictable xr.leftDensity ur.leftDensity
  refine ⟨u,gap x u,up,vp,fun a b _ => ?_⟩
  rw [← pj,← pa] at he ⊢
  rw [← pa] at vp
  exact tests_of_tilt (gap_data upper ur.predictable vp he) a b R hc

def GapCoupling (α γ : ℝ) : Prop :=
  ∀ i : Option Stable.Index, orderedAlpha i = α →
    ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 →
      Unified.Local17.Physical.moment δ 4 < 1 →
      Unified.Local17.Physical.moment δ 4 < Unified.Local17.Physical.moment ν 4 →
      ∃ w : OrderedWeakPair.{0} i γ ν δ, GapEquation w

theorem gap_survival (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    ∃ R A : ℝ, 4 ≤ R ∧ 0 < A ∧ ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 →
      ∀ w : OrderedWeakPair.{v} i γ ν δ, GapEquation w →
        letI := w.m
        singleSurvival w.P w.Z δ R A := by
  let α := orderedAlpha i
  have ap : 0 < α := by
    unfold α
    cases i with
    | none => exact (by norm_num : (0:ℝ)<2)
    | some e => exact zero_lt_one.trans e.property.1
  have hj : 1 ≤ α*γ := by rw [mul_comm]; exact (div_le_iff₀ ap).mp hg.1
  have hd : 0 < α-α*γ := sub_pos.mpr (mul_lt_of_lt_one_right ap hg.2)
  obtain ⟨R,C,hr,hc,hp⟩ := choose_constants α γ
  refine ⟨R,survivalPrice (α-α*γ) (α*γ) C,hr,survival_price_pos _ _ hc,?_⟩
  intro ν δ nz nd w hw
  letI := w.m
  letI := w.pr
  letI := w.ic
  letI := w.rc
  obtain ⟨u,v,_,path,tests⟩ := gap_tests nz nd w hw R hc
  have lo := (w.lower.resolve_right (fun h => nz h.1)).2
  have poles := split_poles (Original.ordered_poles w.upper)
    (Original.ordered_poles lo) w.split
  exact excess_survival poles path hr hd hj hc hp.1
    (by rw [sub_add_cancel]; exact hp.2) tests


theorem gap_of_driven (nd : δ ≠ 0) (w : OrderedWeakPair.{v} i γ ν δ)
    (nz : ν ≠ 0) (hw : Driven w) : GapEquation w := by
  letI := w.m
  letI := w.pr
  letI := w.ic
  letI := w.rc
  obtain ⟨u,v,hu,hv,he⟩ := hw
  let x : Paths.Field w.Ω := fun t ω y => u t ω y + v t ω y
  have e : gap x u = v := by
    funext t ω y
    exact add_tsub_cancel_left (u t ω y) (v t ω y)
  have vp := (data_of_pair nz nd w u v hu hv).2
  refine ⟨x,u,?_,hu.predictable,?_,hu.leftDensity,?_⟩
  · exact hu.predictable.add hv.predictable
  · cases i with
    | none =>
      obtain ⟨W,N,h,_⟩ := he
      exact h.paths.leftDensity
    | some a =>
      obtain ⟨W,N,h,_⟩ := he
      exact h.paths.leftDensity
  · rw [e]
    cases i with
    | none =>
      obtain ⟨W,N,h,d⟩ := he
      exact (white_data (sum_positive nd ν) h hu.predictable vp d).tilt
    | some a =>
      obtain ⟨W,N,h,d⟩ := he
      exact (jump_data (sum_positive nd ν) h hu.predictable vp d).tilt

theorem gap_coupling_of_drivers (h : ExcessCoupling α γ) : GapCoupling α γ := by
  intro i e ν δ nz nd small low
  obtain ⟨w,hw⟩ := h i e ν δ nz nd small low
  exact ⟨w,gap_of_driven nd w nz hw⟩

end SHEUnified.Group12.Increment
end
#print axioms SHEUnified.Group12.Increment.gap_representatives
#print axioms SHEUnified.Group12.Increment.gap_tests
#print axioms SHEUnified.Group12.Increment.gap_survival
#print axioms SHEUnified.Group12.Increment.gap_coupling_of_drivers
