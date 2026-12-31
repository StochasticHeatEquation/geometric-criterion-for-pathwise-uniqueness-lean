import Unified.Gain37.Rates
import Unified.DotTakeover.SampleUpperCanonicalRadius

/-! Transport the two short estimates to the actual L02 PaperGrid.
In the late test the NNReal subtraction is proved to be untruncated. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Gain37
open ManyLog Local16 Local17.Physical
universe u
variable {α γ : ℝ} {w : Windows} {d : Data α γ}
    {e : Errors.{u} α γ w} {p : ℕ → Pair.{u} α γ}
set_option maxHeartbeats 1800000
open SHEG14.FirstHit (PaperGrid meshSize samplingUnit samplingTau_eq)
open Local16.Window05 (k massPower)
open DotTakeover.SampleUpper
open DotTakeover.Occupation (sampleTime piMass)
open DotTakeover.EarlyWindow (sampleTimes sampleCenters)

def grid (d : Data α γ) (w : Windows) (i : ℕ) (t : ℝ≥0) : PaperGrid :=
  ⟨t,i,w.D.toNNReal,d.b⟩

theorem four (w : Windows) : 4 ≤ w.D.toNNReal := by
  rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ w.D_pos.le]
  norm_num
  linarith [w.H_large,w.D_large]

theorem mesh_eq (i : ℕ) : (meshSize i : ℝ) = ManyLog.h i := by
  unfold meshSize ManyLog.h
  push_cast
  rfl

theorem q_eq (d : Data α γ) (w : Windows) (i : ℕ) (t : ℝ≥0) :
    ((grid d w i t).q : ℝ) = w.u i := by
  change ((meshSize i / w.D.toNNReal : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_div,mesh_eq,Real.coe_toNNReal _ w.D_pos.le]
  rfl

theorem delta_eq (d : Data α γ) (w : Windows) (i : ℕ) (t : ℝ≥0) :
    ((grid d w i t).Δ (massPower α γ) : ℝ) = w.Δ d i := by
  rw [paper_delta_eq _ (four w),q_eq]
  rfl

theorem tau_eq (d : Data α γ) (w : Windows) (i : ℕ) (t : ℝ≥0) :
    ((grid d w i t).τ : ℝ) = ManyLog.tau (w.u i) := by
  rw [PaperGrid.τ,samplingTau_eq,q_eq]
  rfl

theorem count_eq (d : Data α γ) (w : Windows) (i : ℕ) (t : ℝ≥0) :
    (grid d w i t).J (massPower α γ) = w.J d i := by
  let g := grid d w i t
  change ⌊(g.τ:ℝ)/(g.Δ (massPower α γ):ℝ)⌋₊ = _
  rw [tau_eq,delta_eq]
  rfl

theorem late_clock (d : Data α γ) (w : Windows) (i : ℕ) (t : ℝ≥0)
    (j : Fin ((grid d w i t).J (massPower α γ))) :
    (((grid d w i t).T - (grid d w i t).v (massPower α γ) j : ℝ≥0):ℝ) =
      2*ManyLog.tau (w.u i)-(j.val:ℝ)*w.Δ d i := by
  let g := grid d w i t
  have hj : j.val < w.J d i := j.isLt.trans_eq (count_eq d w i t)
  have sub : (g.T:ℝ) - (g.v (massPower α γ) j:ℝ) =
      2*ManyLog.tau (w.u i)-(j.val:ℝ)*w.Δ d i := by
    unfold PaperGrid.T PaperGrid.v SHEG14.FirstHit.sampleTerminal SHEG14.FirstHit.sampleGrid
    simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast]
    rw [tau_eq,delta_eq]
    push_cast
    ring
  have hv : g.v (massPower α γ) j ≤ g.T := by
    rw [← NNReal.coe_le_coe]
    exact sub_nonneg.mp (by rw [sub]; exact (w.last_positive d i j.val hj).le)
  rw [NNReal.coe_sub hv]
  exact sub

def Early (d : Data α γ) (w : Windows) (K : Family) (i : ℕ) (fee : ℝ) :=
  let g := grid d w i 0
  ∀ x : ℝ, |x| ≤ 2 → ∀ j : ℕ, 0 < j → j ≤ g.J (massPower α γ) →
    Hit27.ShortError (K ((j:ℝ≥0)*g.Δ (massPower α γ))) (innerTest x w.R g.q d.b)
      ((j:ℝ)*(g.Δ (massPower α γ):ℝ)) (massPower α γ) w.lap fee

def Late (d : Data α γ) (w : Windows) (K : Family) (i : ℕ) (fee : ℝ) :=
  ∀ t : ℝ≥0, 5/4 ≤ t → t ≤ 3/2 → ∀ x : ℝ, |x| ≤ 2 →
  let g := grid d w i t
  ∀ j : Fin (g.J (massPower α γ)),
    Hit27.ShortError (K (g.T - g.v (massPower α γ) j)) (Hit27.test x w.R g.q d.b)
      ((g.T - g.v (massPower α γ) j : ℝ≥0):ℝ) (massPower α γ) w.lap fee

theorem early {K : Family} {i : ℕ} {z : ℝ} (h : BothShort d w K i z) :
    Early d w K i z := by
  intro x hx j hj hu
  let g := grid d w i 0
  have eq : (j:ℝ≥0)*g.Δ (massPower α γ) = ((j:ℝ)*w.Δ d i).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_natCast,delta_eq,
      Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) (w.step_positive d i).le)]
  rw [eq,delta_eq,q_eq]
  exact (h x hx).1 j hj (hu.trans_eq (count_eq d w i 0))

theorem late {K : Family} {i : ℕ} {z : ℝ} (h : BothShort d w K i z) :
    Late d w K i z := by
  intro t _ _ x hx g j
  have hj : j.val < w.J d i := j.isLt.trans_eq (count_eq d w i t)
  have q := (h x hx).2 j.val hj
  have eq := late_clock d w i t j
  have pf : Hit27.test x w.R g.q d.b =
      price x (3*w.R*w.r i/4) (w.η d i^2) := by
    unfold Hit27.test price
    rw [q_eq,show 3/4*w.R*Real.sqrt (w.u i) = 3*w.R*w.r i/4 by unfold Windows.r; ring]
    rfl
  rw [pf]
  dsimp only at q
  rw [← eq,Real.toNNReal_coe] at q
  exact q

theorem paper_both {K : ℕ → Family} {i : ℕ}
    (h : Fees p (fun n => BothShort d w (K n) i)) :
    Fees p (fun n => Early d w (K n) i) ∧ Fees p (fun n => Late d w (K n) i) := by
  obtain ⟨z,nn,rate,ok⟩ := h
  exact ⟨⟨z,nn,rate,ok.mono fun _ hn => early hn⟩,
    ⟨z,nn,rate,ok.mono fun _ hn => late hn⟩⟩

end Unified.Gain37
