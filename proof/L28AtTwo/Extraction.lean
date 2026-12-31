import L28AtTwo.Original
import Actual.OrderedData
/-! Direct extraction from the production regularization limit. -/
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
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath white_original marked_original)
variable {q H a β K A D γ : ℝ} {hq : 2 < q} {hk : 0 < K}
    {Z : ℕ → Stage.{u,w} q H a β K A D hq hk}
    {X : ∀ n, Paths.Process (Z n).Ω} {v : ∀ n, Paths.Field (Z n).Ω}
    {μ : State} {j : Stable.Index}
    {W : ∀ n, GaussianAt (Z n)} {N : ∀ n, PoissonAt j (Z n)}
variable {ν : ℕ → State}

def trialSpace (z : Stage.{u,w} q H a β K A D hq hk) : G23.JointLaw.Space.{u} where
  Ω := z.Ω
  m := z.m
  P := z.P
  prob := z.pr
  ℱ := z.F
  complete := z.fc
  rc := z.rc

def trialFamily (Z : ℕ → Stage.{u,w} q H a β K A D hq hk)
    (X : ∀ n, Paths.Process (Z n).Ω) (v : ∀ n, Paths.Field (Z n).Ω)
    (n : ℕ) : Family.{u} 1 where
  S := trialSpace (Z n)
  Y := fun _ => X n
  v := fun _ => v n

theorem one_coord {E : Type*} (Y : Fin 1 → E) : Y = fun _ => Y 0 :=
  funext fun i => congrArg Y (Subsingleton.elim i 0)

theorem white_extract {c : ℕ → Scheme 2} (ok : RootAux.Admissible 2 γ) (hμ : μ ≠ 0)
    (reg : (config ok).Regime c .power) (init : Tendsto ν atTop (𝓝 μ))
    (paths : ∀ n, letI := (Z n).m; letI := (Z n).pr; letI := (Z n).fc; letI := (Z n).rc; WhitePath (W n) (c n) γ (ν n) (X n) (v n)) :
    ∃ (φ : ℕ → ℕ) (S : G23.JointLaw.Space.{u}) (B : WhiteNoise S.P S.ℱ)
      (Y : Paths.Process S.Ω) (y : Paths.Field S.Ω), StrictMono φ ∧
      Gaussian.Solution B γ μ Y y ∧
      AtTwo (fun n => Z (φ n)) (fun n => X (φ n))
        (fun n => letI := (Z (φ n)).m; letI := (Z (φ n)).pr; whiteCode (W (φ n)))
        S.P Y (whiteCode B) := by
  let r := trialFamily Z X v
  have eq (n : ℕ) (i : Fin 1) : ClockRoot.WhiteEquation
      (P := (r n).S.P) (F := (r n).S.ℱ) (W n) (c n) γ (ν n) ((r n).Y i) ((r n).v i) := by
    letI := (Z n).m
    letI := (Z n).pr
    letI := (Z n).fc
    letI := (Z n).rc
    exact ⟨(paths n).data,(paths n).equation⟩
  obtain ⟨φ,S,B,y,Y,hφ,heq,_,hsl⟩ := (regularization_limit_white (r := r)
    (ν := fun n _ => ν n) (μ := fun _ => μ) ok reg (fun _ => init) W eq).2 id strictMono_id
  have p : WhitePath B .power γ μ (Y 0) (y 0) :=
    ⟨⟨ok.power,ok.sub⟩,(heq 0).choose,(heq 0).choose_spec⟩
  refine ⟨φ,S,B,Y 0,y 0,hφ,white_original p hμ,?_⟩
  rw [one_coord Y,one_coord y] at hsl
  exact white_allSlices (Z := fun n => Z (φ n)) (X := fun n => X (φ n))
    (v := fun n => v (φ n)) (W := fun n => W (φ n)) (Q := S.P) (F := S.ℱ)
    (Y := Y 0) (y := y 0) (W₀ := B) hsl

theorem mark_extract {c : ℕ → Scheme j.val} (ok : RootAux.Admissible j.val γ) (hμ : μ ≠ 0)
    (reg : (config ok).Regime c .power) (init : Tendsto ν atTop (𝓝 μ))
    (paths : ∀ n, letI := (Z n).m; letI := (Z n).pr; letI := (Z n).fc; letI := (Z n).rc; MarkedPath (N n) (c n) γ (ν n) (X n) (v n)) :
    ∃ (φ : ℕ → ℕ) (S : G23.JointLaw.Space.{u}) (B : Stable.MarkedPRM j S.P S.ℱ)
      (Y : Paths.Process S.Ω) (y : Paths.Field S.Ω), StrictMono φ ∧
      Stable.LocalSolution B γ μ Y y ∧
      AtTwo (fun n => Z (φ n)) (fun n => X (φ n))
        (fun n => letI := (Z (φ n)).m; letI := (Z (φ n)).pr; jumpCode (N (φ n)))
        S.P Y (jumpCode B) := by
  let r := trialFamily Z X v
  have eq (n : ℕ) (i : Fin 1) : ClockRoot.MarkedEquation
      (P := (r n).S.P) (F := (r n).S.ℱ) (N n) (c n) γ (ν n) ((r n).Y i) ((r n).v i) := by
    letI := (Z n).m
    letI := (Z n).pr
    letI := (Z n).fc
    letI := (Z n).rc
    exact ⟨(paths n).data,(paths n).equation⟩
  obtain ⟨φ,S,B,y,Y,hφ,heq,_,hsl⟩ := (regularization_limit_jump (r := r)
    (ν := fun n _ => ν n) (μ := fun _ => μ) ok reg (fun _ => init) N eq).2 id strictMono_id
  have p : MarkedPath B .power γ μ (Y 0) (y 0) :=
    ⟨⟨ok.power,ok.sub⟩,(heq 0).choose,(heq 0).choose_spec⟩
  refine ⟨φ,S,B,Y 0,y 0,hφ,marked_original p hμ,?_⟩
  rw [one_coord Y,one_coord y] at hsl
  exact mark_allSlices (Z := fun n => Z (φ n)) (X := fun n => X (φ n))
    (v := fun n => v (φ n)) (N := fun n => N (φ n)) (Q := S.P) (F := S.ℱ)
    (Y := Y 0) (y := y 0) (N₀ := B) hsl

end DS5.Grid.AtTwoProof
