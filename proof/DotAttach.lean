import DotCompact

/-! Conditional coupling and independence through all rational cuts.
The extension is based on the first driver space. Its conditional law
adjoins an entire vector of densities, not a new independent driver. -/
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem Group17.StableArray Group17.Noise
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (LocalField)
open SHEClosed.Actual.PathSpace (path path_meas field_known display)
open SHEClosed.Actual.PathSpace.Group08
open SHEClosed.Actual.Limit (start represent_box)
open SHEClosed.Actual.Tight hiding State
open G23.Fields G23.Coefficient
open scoped NNReal ENNReal G23.Coefficient.Parameters
noncomputable section
namespace DotIntegrals.Regularization
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000
variable {m : ℕ} {a γ : ℝ} {D : Type} [MeasurableSpace D] [TopologicalSpace D]
  [BorelSpace D] [PolishSpace D]

variable {r : ℕ → Family.{u} m} {ν : ℕ → Fin m → State} {μ : Fin m → State}
    {s : ℕ → Scheme a}

open G23.FixedProjection (white_past white_future_meas white_same marked_same)

theorem attach_white (ok : RootAux.Admissible 2 γ) {c : ℕ → Scheme 2}
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (W : ∀ n, WhiteNoise (r n).S.P (r n).S.ℱ)
    (eq : ∀ n i, ClockRoot.WhiteEquation (W n) (c n) γ (ν n i) ((r n).Y i) ((r n).v i)) :
    ∃ (φ : ℕ → ℕ) (S : G23.JointLaw.Space.{u}) (B : WhiteNoise S.P S.ℱ)
        (v : Fin m → Paths.Field S.Ω), StrictMono φ ∧
      Realized S.P S.ℱ (raw v (packWhite ∘ whiteSheet B)) v ∧
      TendstoInDistribution (fun n => raw (r (φ n)).v (packWhite ∘ whiteSheet (W (φ n))))
        atTop (raw v (packWhite ∘ whiteSheet B)) (fun n => (r (φ n)).S.P) S.P := by
  have hin n := input_white (q:=r n) ok (eq n)
  let A := fun n => whiteSheet (W n)
  obtain ⟨φ,q,hφ,hy,hl⟩ := attach_vec (A:=A) init hin (fun n => whiteSheet_meas (W n))
    (fun n => white_same (S:=(r n).S) (T:=(r 0).S) (W n) (W 0))
  have hi : WhiteCuts (W 0) (Group17.Noise.law q) (fields q) (old q) := by
    intro s hs
    have hf : Continuous (atCut m (s:ℝ).toNNReal (whiteProj (.past s))) :=
      (continuous_pi fun i => (pastField_cont _).comp
        ((continuous_apply i).comp continuous_snd)).prodMk
        ((cont_white (.past s)).comp continuous_fst)
    have hc := pass_factor hf ((cont_white (.future s)).comp continuous_fst) hl (by
      intro n
      have hp : Measurable[(r (φ n)).S.ℱ (s:ℝ).toNNReal]
          (whiteProj (.past s) ∘ A (φ n)) :=
        white_past (S:=(r (φ n)).S) (W (φ n)) s hs
      have hu : Measurable[futureNoise (W (φ n)).value (s:ℝ).toNNReal]
          (whiteProj (.future s) ∘ A (φ n)) :=
        white_future_meas (S:=(r (φ n)).S) (W (φ n)) s hs
      exact indep_of_indep_of_le ((W (φ n)).future _)
        ((Family.past (hin (φ n)) _).prodMk hp).comap_le hu.comap_le)
    exact hc
  let J := whiteFil (W 0) hy (fields_meas q)
  let B := Group17.Noise.liftedWhite (W 0) hy (fields_meas q) hi
  let S : G23.JointLaw.Space.{u} := {Ω := Lift q, P := Group17.Noise.law q, ℱ := J}
  let v := fun i : Fin m => display (coord (fields q) i)
  have hr : Represents (Group17.Noise.law q) (fields q) J := Group17.Noise.represents _ _
  have hv (i : Fin m) : path (v i) = coord (fields q) i := (hr i).2.1
  refine ⟨φ,S,B,v,hφ,raw_realized (fun i => (hr i).1) (fun i => (hr i).2.2.1) _,?_⟩
  refine (hl.continuous_comp (toObserved_cont packWhite_cont)).congr (fun _ => .refl _ _) ?_
  filter_upwards with ω
  exact Prod.ext (funext fun i => congrArg embedPath (congrFun (hv i).symm ω)) rfl

theorem attach_jump {α : Stable.Index} (ok : RootAux.Admissible α.val γ)
    {c : ℕ → Scheme α.val}
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (B : ∀ n, Stable.MarkedPRM α (r n).S.P (r n).S.ℱ)
    (eq : ∀ n i, ClockRoot.MarkedEquation (B n) (c n) γ (ν n i) ((r n).Y i) ((r n).v i)) :
    ∃ (φ : ℕ → ℕ) (S : G23.JointLaw.Space.{u}) (J : Stable.MarkedPRM α S.P S.ℱ)
        (v : Fin m → Paths.Field S.Ω), StrictMono φ ∧
      Realized S.P S.ℱ (raw v (pack ∘ fullArray J .all)) v ∧
      TendstoInDistribution (fun n => raw (r (φ n)).v (pack ∘ fullArray (B (φ n)) .all))
        atTop (raw v (pack ∘ fullArray J .all)) (fun n => (r (φ n)).S.P) S.P := by
  have hin n := input_jump (q:=r n) ok (eq n)
  let A := fun n => fullArray (B n) .all
  obtain ⟨φ,q,hφ,hy,hl⟩ := attach_vec (A:=A) init hin
    (fun n => fullArray_meas_filtered (B n) .all)
    (fun n => marked_same (S:=(r n).S) (T:=(r 0).S) (B n) (B 0))
  have hi : MarkCuts (B 0) (Group17.Noise.law q) (fields q) (old q) := by
    intro s hs
    have he (n : ℕ) (c : Side) :
        Measurable[evaluations (B n) c] (Group17.StableArray.project c ∘ A n) := by
      dsimp only [A]
      rw [project_fullArray]
      exact fullArray_meas_eval (B n) c
    exact Group17.Noise.cut_from_driver (A:=fun n => A (φ n)) (Z:=fun n => (r (φ n)).vec)
      (Y:=A 0 ∘ old q) (X:=fields q)
      (fun n => B (φ n)) s hs (cont_proj (.past s)) (cont_proj (.future s))
      (fun n => Family.past (hin (φ n)) _) (fun n => he (φ n) (.past s))
      (fun n => he (φ n) (.future s)) hl
  let K := markFil (B 0) hy (fields_meas q)
  let J := Group17.Noise.liftedPRM (B 0) hy (fields_meas q) hi
  let S : G23.JointLaw.Space.{u} := {Ω := Lift q, P := Group17.Noise.law q, ℱ := K}
  let v := fun i : Fin m => display (coord (fields q) i)
  have hr : Represents (Group17.Noise.law q) (fields q) K := Group17.Noise.represents _ _
  have hv (i : Fin m) : path (v i) = coord (fields q) i := (hr i).2.1
  have hh : A 0 ∘ old q =ᵐ[Group17.Noise.law q] fullArray J .all :=
    Group17.Noise.exact_full (B 0) hy (fields_meas q) hi .all
  refine ⟨φ,S,J,v,hφ,raw_realized (fun i => (hr i).1) (fun i => (hr i).2.2.1) _,?_⟩
  refine (hl.continuous_comp (toObserved_cont pack_cont)).congr (fun _ => .refl _ _) ?_
  filter_upwards [hh] with ω hw
  exact Prod.ext (funext fun i => congrArg embedPath (congrFun (hv i).symm ω)) (congrArg pack hw)

end DotIntegrals.Regularization
end
