import Unified.Theory15.CrossOrbit
import Unified.Theory15.WitnessOrbit

open MeasureTheory ProbabilityTheory Set Filter SheTheorem TopologicalSpace
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Theory15
open Shift Resolve Stable

universe u v
variable {Ω : Type u} {Δ : Type v} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    {γ : ℝ} {b : Index} {μ : State}
    {X : Paths.Process Ω} {Y : Paths.Process Δ} {z : Paths.Field Ω} {y : Paths.Field Δ}
    {τ : Ω → ℝ≥0} {σ : Δ → ℝ≥0}

theorem CadKernel.congr_law {K J : ℝ≥0 → Kernel State State} (e : K = J)
    (L : CadKernel K) (R : CadKernel J) : L.law = R.law := by
  subst J
  exact L.unique R

/-- Full initial-state range, with a genuine null solution at zero. -/
theorem white_full (hg : 1/2 ≤ γ ∧ γ < 1) (ν : State) :
    ∃ (S : Type u) (l : MeasurableSpace S) (R : Measure S) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 l) (_ : H.IsComplete R) (_ : H.IsRightContinuous)
      (V : WhiteNoise R H) (Z : Paths.Process S) (a : Paths.Field S),
      WhiteStart V γ (fun _ => ν) Z a := by
  by_cases hn : ν = 0
  · subst ν
    obtain ⟨μ,hμ⟩ := nonzero_state
    obtain ⟨S,l,R,p,H,c,r,V,_⟩ := white_witness.{u} hg μ hμ
    exact ⟨S,l,R,p,H,c,r,V,_,_,null_white V hg⟩
  obtain ⟨S,l,R,p,H,c,r,V,Z,a,h⟩ := white_witness.{u} hg ν hn
  exact ⟨S,l,R,p,H,c,r,V,Z,a,(white_start_iff.mp h).2⟩

/-- Compare coordinate laws of two existing solutions before projecting to
a single time. Neither the carrier nor the choice of kernel is shared. -/
theorem white_universe (hg : 1/2 ≤ γ ∧ γ < 1) :
    whiteKernel.{u} hg = whiteKernel.{v} hg := by
  funext t
  ext ν : 1
  obtain ⟨S,l,R,p,H,c,r,V,Z,a,h⟩ := white_full.{u} hg ν
  obtain ⟨S',l',R',p',H',c',r',V',Z',a',g⟩ := white_full.{v} hg ν
  exact (white_from_state h t).symm.trans ((trajectory_eval h.1.paths.adapted
    g.1.paths.adapted (white_across h g) t).trans (white_from_state g t))

theorem white_cad_universe (hg : 1/2 ≤ γ ∧ γ < 1)
    (L : CadKernel (whiteKernel.{u} hg)) (R : CadKernel (whiteKernel.{v} hg)) :
    L.law = R.law :=
  CadKernel.congr_law (white_universe.{u,v} hg) L R

/-- One trajectory kernel for all sample universes. -/
def whiteLaw (hg : 1/2 ≤ γ ∧ γ < 1) : CadKernel (whiteKernel.{0} hg) :=
  (white_cad_actual.{0} hg).some

theorem whiteLaw_zero (hg : 1/2 ≤ γ ∧ γ < 1) :
    (whiteLaw hg).law 0 = Measure.dirac zeroCad :=
  (whiteLaw hg).zero (white_origin_zero hg (white_witness.{0} hg))

theorem whiteLaw_project (hg : 1/2 ≤ γ ∧ γ < 1) (ν : State) (t : ℝ≥0) :
    ((whiteLaw hg).law ν).map (cadAt t) = whiteKernel.{u} hg t ν := by
  rw [← white_universe.{0,u} hg]
  exact white_projection hg (white_witness.{0} hg) (whiteLaw hg) ν t

/-- Full initial-state range, with a genuine null solution at zero. -/
theorem jump_full (hg : 1/b.val ≤ γ ∧ γ < 1) (ν : State) :
    ∃ (S : Type u) (l : MeasurableSpace S) (R : Measure S) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 l) (_ : H.IsComplete R) (_ : H.IsRightContinuous)
      (V : MarkedPRM b R H) (Z : Paths.Process S) (a : Paths.Field S),
      JumpStart V γ (fun _ => ν) Z a := by
  by_cases hn : ν = 0
  · subst ν
    obtain ⟨μ,hμ⟩ := nonzero_state
    obtain ⟨S,l,R,p,H,c,r,V,_⟩ := jump_witness.{u} (b:=b) hg μ hμ
    exact ⟨S,l,R,p,H,c,r,V,_,_,null_jump V hg⟩
  obtain ⟨S,l,R,p,H,c,r,V,Z,a,h⟩ := jump_witness.{u} (b:=b) hg ν hn
  exact ⟨S,l,R,p,H,c,r,V,Z,a,(jump_start_iff.mp h).2⟩

/-- Compare coordinate laws of two existing solutions before projecting to
a single time. Neither the carrier nor the choice of kernel is shared. -/
theorem jump_universe (hg : 1/b.val ≤ γ ∧ γ < 1) :
    jumpKernel.{u} (b:=b) hg = jumpKernel.{v} (b:=b) hg := by
  funext t
  ext ν : 1
  obtain ⟨S,l,R,p,H,c,r,V,Z,a,h⟩ := jump_full.{u} (b:=b) hg ν
  obtain ⟨S',l',R',p',H',c',r',V',Z',a',g⟩ := jump_full.{v} (b:=b) hg ν
  exact (jump_from_state h t).symm.trans ((trajectory_eval h.1.paths.adapted
    g.1.paths.adapted (jump_across h g) t).trans (jump_from_state g t))

theorem jump_cad_universe (hg : 1/b.val ≤ γ ∧ γ < 1)
    (L : CadKernel (jumpKernel.{u} (b:=b) hg)) (R : CadKernel (jumpKernel.{v} (b:=b) hg)) :
    L.law = R.law :=
  CadKernel.congr_law (jump_universe.{u,v} (b:=b) hg) L R

/-- One trajectory kernel for all sample universes. -/
def jumpLaw (hg : 1/b.val ≤ γ ∧ γ < 1) : CadKernel (jumpKernel.{0} (b:=b) hg) :=
  (jump_cad_actual.{0} hg).some

theorem jumpLaw_zero (hg : 1/b.val ≤ γ ∧ γ < 1) :
    (jumpLaw (b:=b) hg).law 0 = Measure.dirac zeroCad :=
  (jumpLaw (b:=b) hg).zero (jump_origin_zero hg (jump_witness.{0} (b:=b) hg))

theorem jumpLaw_project (hg : 1/b.val ≤ γ ∧ γ < 1) (ν : State) (t : ℝ≥0) :
    ((jumpLaw (b:=b) hg).law ν).map (cadAt t) = jumpKernel.{u} (b:=b) hg t ν := by
  rw [← jump_universe.{0,u} (b:=b) hg]
  exact jump_projection hg (jump_witness.{0} (b:=b) hg) (jumpLaw (b:=b) hg) ν t

end Unified.Theory15
