import L28AtTwo.Extraction
import DS5Experiment

/-! Compactness and time two for an existing R14 experiment sequence.
The two auxiliary bounds can be requested before drawing any experiments.
No assumption concerns the law of a limiting path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem Group17.StableArray
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.PathSpace.Group08
open DotIntegrals.Regularization G23.Fields G23.Coefficient
open SHEUnified.PairFive.Repair (Stage)
open Unified.Local16.Strong (Fixed)
open Unified.Couple (whiteCode jumpCode WhiteIndex JumpIndex)
open scoped NNReal ENNReal G23.Coefficient.Parameters
namespace DS5.Grid.AtTwoProof
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEUnified.PairFive (labels)
open SHEUnified.PairFive.Restart (Room)

/-- Keep the global threshold positive, even off the positive mesh. -/
def fineXi (f : ℝ → ℝ) (h : ℝ) := if 0 < h then min (f h) h else f h

def farRadius (g : ℝ → ℝ) (h : ℝ) := max (g h) h⁻¹

theorem threshold_pos {f g : ℝ → ℝ} (hfg : ∀ h, 0 < f h ∧ 0 < g h) :
    ∀ h, 0 < fineXi f h ∧ 0 < farRadius g h := by
  intro h
  refine ⟨?_,lt_of_lt_of_le (hfg h).2 (le_max_left _ _)⟩
  unfold fineXi
  split
  · exact lt_min (hfg h).1 ‹0 < h›
  · exact (hfg h).1

theorem keep_room {α h : ℝ} {f g : ℝ → ℝ} {b : Fixed α} (hh : 0 < h)
    (ok : Room b (fineXi f h) (farRadius g h)) : Room b (f h) (g h) := by
  have he : fineXi f h = min (f h) h := if_pos hh
  have hr : g h + 1 ≤ farRadius g h + 1 := add_le_add (le_max_left _ _) le_rfl
  refine ⟨ok.1.trans (he.le.trans (min_le_left _ _)),fun ha => ?_⟩
  exact (Icc_subset_Icc (neg_le_neg hr) hr).trans (ok.2 ha)

theorem regime_of_room {α γ : ℝ} (ok : RootAux.Admissible α γ)
    {f g : ℝ → ℝ} {b : ℕ → Fixed α} {s : ℕ → ℝ} (hp : ∀ n, 0 < s n)
    (hs : Tendsto s atTop (𝓝 0))
    (room : ∀ n, Room (b n) (fineXi f (s n)) (farRadius g (s n))) :
    (config ok).Regime (fun n => (b n).scheme) .power := by
  refine .exhausting (fun n => (b n).ξ) (fun n => (b n).pos) (fun n => (b n).A)
    (fun n => (b n).interval) (fun n => (b n).bounded) (fun n => (b n).full) ?_ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun n => (b n).pos.le) (fun n => (room n).1.trans ?_)
    exact (show fineXi f (s n) = min (f (s n)) (s n) from if_pos (hp n)).le.trans
      (min_le_right _ _)
  · intro R hR
    filter_upwards [hs.eventually (gt_mem_nhds (inv_pos.mpr hR))] with n hn
    rcases lt_or_eq_of_le ok.upper with h|h
    · have h₁ : R ≤ (s n)⁻¹ := by simpa using inv_anti₀ (hp n) (le_of_lt hn)
      have h₂ : R ≤ farRadius g (s n) + 1 :=
        (h₁.trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
      exact (Icc_subset_Icc (neg_le_neg h₂) h₂).trans ((room n).2 h)
    · rw [(b n).full h]
      exact subset_univ _

variable {q H a β K A D γ : ℝ} {hq : 2 < q} {hk : 0 < K}
    {Z : ℕ → Stage.{u,w} q H a β K A D hq hk}
    {X : ∀ n, Paths.Process (Z n).Ω} {v : ∀ n, Paths.Field (Z n).Ω}
    {μ : State} {j : Stable.Index}
    {W : ∀ n, GaussianAt (Z n)} {N : ∀ n, PoissonAt j (Z n)}
variable {T : ∀ n, labels (Z n).h → (Z n).Ω → (Z n).Ω}
    {f g : ℝ → ℝ} {σ η k b R p₀ B₀ : ℝ}

theorem white_trial_limit (ok : RootAux.Admissible 2 γ) (hμ : μ ≠ 0)
    (hσ : 0 < σ) (hη : 0 < η) (mesh : Tendsto (fun n => (Z n).h) atTop (𝓝 0))
    (run : ∀ n, (Z n).h < min σ η →
      WhiteExperiment (Z n) (X n) (T n) (W n) γ (fineXi f (Z n).h)
        (farRadius g (Z n).h) k b R p₀ μ) :
    ∃ (φ : ℕ → ℕ) (S : G23.JointLaw.Space.{u}) (B : WhiteNoise S.P S.ℱ)
      (Y : Paths.Process S.Ω) (y : Paths.Field S.Ω), StrictMono φ ∧
      (∀ n, (Z (φ n)).h < min σ η) ∧ Gaussian.Solution B γ μ Y y ∧
      AtTwo (fun n => Z (φ n)) (fun n => X (φ n))
        (fun n => letI := (Z (φ n)).m; letI := (Z (φ n)).pr; whiteCode (W (φ n)))
        S.P Y (whiteCode B) := by
  obtain ⟨ψ,hψ,hs⟩ := extraction_of_eventually_atTop
    (mesh.eventually (gt_mem_nhds (lt_min hσ hη)))
  have data (n : ℕ) :
      letI := (Z (ψ n)).m
      letI := (Z (ψ n)).pr
      letI := (Z (ψ n)).fc
      letI := (Z (ψ n)).rc
      ∃ (d : Fixed 2) (x : Paths.Field (Z (ψ n)).Ω),
        Room d (fineXi f (Z (ψ n)).h) (farRadius g (Z (ψ n)).h) ∧
        WhitePath (W (ψ n)) d.scheme γ μ (X (ψ n)) x := by
    letI := (Z (ψ n)).m
    letI := (Z (ψ n)).pr
    letI := (Z (ψ n)).fc
    letI := (Z (ψ n)).rc
    obtain ⟨_,_,_,_,d,x,room,p,_,_⟩ := run (ψ n) (hs n)
    exact ⟨d,x,room,p⟩
  choose d x room hpath using data
  have reg := regime_of_room ok (fun n => (Z (ψ n)).hh)
    (mesh.comp hψ.tendsto_atTop) room
  obtain ⟨φ,S,B,Y,y,hφ,hsol,hjoint⟩ := white_extract
    (Z := fun n => Z (ψ n)) (X := fun n => X (ψ n)) (W := fun n => W (ψ n))
    (v := x) (ν := fun _ => μ) ok hμ reg tendsto_const_nhds hpath
  exact ⟨ψ ∘ φ,S,B,Y,y,hψ.comp hφ,fun n => hs (φ n),hsol,hjoint⟩

theorem mark_trial_limit (ok : RootAux.Admissible j.val γ) (hμ : μ ≠ 0)
    (hσ : 0 < σ) (hη : 0 < η) (mesh : Tendsto (fun n => (Z n).h) atTop (𝓝 0))
    (run : ∀ n, (Z n).h < min σ η →
      MarkExperiment (Z n) (X n) (T n) (N n) γ (fineXi f (Z n).h)
        (farRadius g (Z n).h) k b R p₀ B₀ μ) :
    ∃ (φ : ℕ → ℕ) (S : G23.JointLaw.Space.{u}) (B : Stable.MarkedPRM j S.P S.ℱ)
      (Y : Paths.Process S.Ω) (y : Paths.Field S.Ω), StrictMono φ ∧
      (∀ n, (Z (φ n)).h < min σ η) ∧ Stable.LocalSolution B γ μ Y y ∧
      AtTwo (fun n => Z (φ n)) (fun n => X (φ n))
        (fun n => letI := (Z (φ n)).m; letI := (Z (φ n)).pr; jumpCode (N (φ n)))
        S.P Y (jumpCode B) := by
  obtain ⟨ψ,hψ,hs⟩ := extraction_of_eventually_atTop
    (mesh.eventually (gt_mem_nhds (lt_min hσ hη)))
  have data (n : ℕ) :
      letI := (Z (ψ n)).m
      letI := (Z (ψ n)).pr
      letI := (Z (ψ n)).fc
      letI := (Z (ψ n)).rc
      ∃ (d : Fixed j.val) (x : Paths.Field (Z (ψ n)).Ω),
        Room d (fineXi f (Z (ψ n)).h) (farRadius g (Z (ψ n)).h) ∧
        MarkedPath (N (ψ n)) d.scheme γ μ (X (ψ n)) x := by
    letI := (Z (ψ n)).m
    letI := (Z (ψ n)).pr
    letI := (Z (ψ n)).fc
    letI := (Z (ψ n)).rc
    obtain ⟨_,_,_,_,d,x,room,p,_,_⟩ := run (ψ n) (hs n)
    exact ⟨d,x,room,p⟩
  choose d x room hpath using data
  have reg := regime_of_room ok (fun n => (Z (ψ n)).hh)
    (mesh.comp hψ.tendsto_atTop) room
  obtain ⟨φ,S,B,Y,y,hφ,hsol,hjoint⟩ := mark_extract
    (Z := fun n => Z (ψ n)) (X := fun n => X (ψ n)) (N := fun n => N (ψ n))
    (v := x) (ν := fun _ => μ) ok hμ reg tendsto_const_nhds hpath
  exact ⟨ψ ∘ φ,S,B,Y,y,hψ.comp hφ,fun n => hs (φ n),hsol,hjoint⟩

end DS5.Grid.AtTwoProof
