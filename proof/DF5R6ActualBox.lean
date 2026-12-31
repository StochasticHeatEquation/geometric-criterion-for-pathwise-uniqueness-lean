import JointTransport.RigidBox
import DF5R4OriginalSlab

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5
open Unified.Local17
set_option maxHeartbeats 980000
universe w

open Unified.JointTransport
attribute [local instance] Rigidity.Pair.m Rigidity.Pair.pr Rigidity.Pair.ic Rigidity.Pair.rc

def asDriver : Driver → Option Stable.Index
  | .white => none
  | .jump a => some a

def ExternalRigid (j : Driver) (γ ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L →
    (∀ w : Rigidity.Pair.{w} (asDriver j) γ L,
      0 ≤ Rigidity.D Φ (SHEClosed.Joint.scaling j.order γ) ρ (401/402) w) ∧
    ∀ q : ℕ → Rigidity.Pair.{w} (asDriver j) γ L,
      Tendsto (fun i => Rigidity.D Φ (SHEClosed.Joint.scaling j.order γ) ρ (401/402) (q i))
        atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun i => Rigidity.slabMean (401/402) I (q i)) atTop (𝓝 0)

variable {j : Driver} {γ L ρ : ℝ} {Φ : FiniteMeasure ℝ → ℝ} {n : ℕ} {p : ℝ × ℝ}

theorem compact_as_pair (c : CompactLaw.{w} j γ ρ Φ L n p) :
    ∃ q : Rigidity.Pair.{w} (asDriver j) γ L,
      p.1 = Rigidity.D Φ (SHEClosed.Joint.scaling j.order γ) ρ (401/402) q ∧
      p.2 = Rigidity.slabMean (401/402) (Icc (-(n:ℝ)) (n:ℝ)) q := by
  obtain ⟨μ,ν,a,b,S,m,Q,iQ,G,rg,cg,X,U,u,v,h,h1,h2⟩ := c
  have aa : Rigidity.inBox L μ := by unfold spectralBox at a; rw [one_div] at a; exact a
  have bb : Rigidity.inBox L ν := by unfold spectralBox at b; rw [one_div] at b; exact b
  have hc : Rigidity.sameDriver (asDriver j) γ Q G μ ν X U u v := by cases j <;> exact h
  let q : Rigidity.Pair.{w} (asDriver j) γ L := {
    Ω := S, m := m, P := Q, pr := iQ, F := G, rc := rg, ic := cg,
    μ := μ, ν := ν, left := aa, right := bb, X := X, U := U, u := u, v := v, common := hc }
  refine ⟨q,h1.trans ?_,h2.trans ?_⟩
  · simp only [unitDefect,atZoom,sub_sub_cancel]
    rfl
  · apply integral_congr_ae
    filter_upwards with ω
    exact setIntegral_congr_set Ioo_ae_eq_Icc.symm

theorem from_external (h : ExternalRigid.{w} j γ ρ Φ) :
    (∀ L : ℝ, 0 < L → ∀ n p, CompactLaw.{w} j γ ρ Φ L n p → 0 ≤ p.1) ∧
      RigiditySequence.{w} j γ ρ Φ := by
  constructor
  · intro L hl n p c
    obtain ⟨q,h1,_⟩ := compact_as_pair c
    exact (h L hl).1 q |>.trans_eq h1.symm
  intro L hl n p c e
  choose q h1 h2 using fun i => compact_as_pair (c i)
  have ht := (h L hl).2 q (by simpa only [h1] using e)
    (Icc (-(n:ℝ)) n) isCompact_Icc
  simpa only [h2] using ht


/-- These are the exact fixed-control statements in the L12 theorem.
The chart and the spectral witness must refer to the same Φ. -/
def AbsorbedAt (j : Driver) (γ : ℝ) {Φ : FiniteMeasure ℝ → ℝ}
    (a : Rigidity.chartData Φ) : Prop :=
  ∀ L : ℝ, 0 < L → Rigidity.fixedControlOnLevels.{w} (asDriver j) γ L
    (SHEClosed.Joint.scaling j.order γ) (401/402) Φ (Rigidity.chartValue a)

theorem l12_actual {γ σ : ℝ} (j : Driver)
    (hg : 1/Physical.orderedAlpha (asDriver j) ≤ γ ∧ γ < 1)
    (spec : OneWidth (Physical.orderedKernel.{w} (asDriver j) hg)
      (SHEClosed.Joint.scaling j.order γ) σ Φ)
    (box : Physical.positiveBoxes Φ)
    (chart : Rigidity.chartData Φ) (abs : AbsorbedAt.{w} j γ chart) :
    UnitRigid.{w} j γ σ Φ := by
  apply from_external
  intro L hl
  cases j with
  | white =>
    have e : Rigidity.Spectral (Physical.orderedKernel.{w} none hg)
        (Physical.powerIndex 2 γ) σ Φ :=
      ⟨⟨spec.positive,spec.upper⟩,spec.meas,spec.dom,box,
        fun b hb => spec.eigen b hb.1 hb.2⟩
    exact Rigidity.rigid_actual_box (i:=none) hg e chart hl
      (by norm_num : (401/402:ℝ) ∈ Ioo (0:ℝ) 1) (abs L hl)
  | jump a =>
    have e : Rigidity.Spectral (Physical.orderedKernel.{w} (some a) hg)
        (Physical.powerIndex a.val γ) σ Φ :=
      ⟨⟨spec.positive,spec.upper⟩,spec.meas,spec.dom,box,
        fun b hb => spec.eigen b hb.1 hb.2⟩
    exact Rigidity.rigid_actual_box (i:=some a) hg e chart hl
      (by norm_num : (401/402:ℝ) ∈ Ioo (0:ℝ) 1) (abs L hl)

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.compact_as_pair
#print axioms CriticalGeometry.DF5.compact_as_pair
#check @CriticalGeometry.DF5.from_external
#print axioms CriticalGeometry.DF5.from_external
#check @CriticalGeometry.DF5.AbsorbedAt
#print axioms CriticalGeometry.DF5.AbsorbedAt
#check @CriticalGeometry.DF5.l12_actual
#print axioms CriticalGeometry.DF5.l12_actual
