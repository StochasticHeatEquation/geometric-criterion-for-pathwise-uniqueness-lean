import DotL11Orthogonal

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


open scoped RealInnerProductSpace AnyRank.Stability
open OrderChain.Rank (H)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {s t : ℝ≥0}

/-- The unweighted scalar observation, before the exponential multiplier.
Using only the scalar observation avoids the full state trace in a white-noise limit. -/
def paired (K e R δ : ℝ) (T : ℝ≥0) (p : TimeGrid s t)
    (W : Fin p.count → Ω → H) (i : Fin p.count) (ω : Ω) :=
  ⟪profileH K e R ((T:ℝ)+δ-p.right i),W i ω⟫

def pairedEnergy (P : Measure Ω) (K e R δ : ℝ) (T : ℝ≥0) (p : TimeGrid s t)
    (W : Fin p.count → Ω → H) :=
  ∑ i, ms P (paired K e R δ T p W i)

theorem projection_energy (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (hd : 0 < δ) (ht : t ≤ T) {p : TimeGrid s t}
    {W : Fin p.count → Ω → H} (h : CellGraph P F p W) :
    MemLp (projectionSum K e R δ T X p W) 2 P ∧
    ms P (projectionSum K e R δ T X p W) ≤ pairedEnergy P K e R δ T p W := by
  let Q (i : Fin p.count) := profileH K e R ((T:ℝ)+δ-p.right i)
  let b (i : Fin p.count) := weight K e R δ T X (p.left i)
  let A := paired K e R δ T p W
  let Y (i : Fin p.count) (ω : Ω) := b i ω * A i ω
  have hl (i : Fin p.count) : p.left i ≤ T := (p.node_le _ i.isLt.le).trans ht
  have hb (i) : Measurable[F (p.left i)] (b i) := weight_meas sol hk hd (hl i)
  have hb' (i) (ω) : |b i ω| ≤ 1 := weight_le hk hd (hl i) ω
  have ha (i) : Measurable[F (p.right i)] (A i) ∧ MemLp (A i) 2 P := by
    obtain ⟨_,_,_,hi⟩ := h i
    have hm : Measurable[F (p.right i)] (A i) := hi.right.const_inner
    refine ⟨hm,hi.mem.of_le_mul (c:=‖Q i‖)
      (hm.mono (F.le _) le_rfl).aestronglyMeasurable ?_⟩
    exact ae_of_all _ fun ω => norm_inner_le_norm (𝕜:=ℝ) (Q i) (W i ω)
  have hm (i) : Measurable[F (p.right i)] (Y i) :=
    ((hb i).mono (F.mono (p.ordered i.val i.isLt)) le_rfl).mul (ha i).1
  have hbnd (i) : ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ ‖A i ω‖ := by
    filter_upwards with ω
    rw [show Y i ω = b i ω * A i ω from rfl,norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb' i ω)
  have h2 (i) : MemLp (Y i) 2 P := (ha i).2.mono
    ((hm i).mono (F.le _) le_rfl).aestronglyMeasurable (hbnd i)
  have hc (i) (z : Ω → ℝ) (hz : Measurable[F (p.left i)] z) (hz2 : MemLp z 2 P) :
      ∫ ω, z ω * Y i ω ∂P = 0 := by
    obtain ⟨_,_,_,hi⟩ := h i
    let y (ω) := (z ω * b i ω) • Q i
    have hy : Measurable[F (p.left i)] y := (hz.mul (hb i)).smul measurable_const
    have hy2 : MemLp y 2 P := by
      refine hz2.of_le_mul (c:=‖Q i‖)
        ((hy.mono (F.le _) le_rfl).aestronglyMeasurable) ?_
      filter_upwards with ω
      dsimp only [y]
      rw [norm_smul,norm_mul,mul_comm ‖Q i‖]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _)
          (by simpa only [Real.norm_eq_abs] using hb' i ω)) (norm_nonneg _)
    refine Eq.trans (integral_congr_ae ?_) (hi.centered y hy hy2)
    filter_upwards with ω
    dsimp only [Y,y,A,paired,Q]
    rw [real_inner_smul_left,mul_assoc]
  have he : projectionSum K e R δ T X p W = fun ω => ∑ i, Y i ω := by
    funext ω
    unfold projectionSum
    apply Finset.sum_congr rfl
    intro i _
    rw [gradient,real_inner_smul_left]
    rfl
  rw [he]
  obtain ⟨hlp,heq⟩ := mesh_orthogonal p Y hm h2 hc
  exact ⟨hlp,heq.le.trans (Finset.sum_le_sum (fun i _ => ms_le (h2 i) (ha i).2 (hbnd i)))⟩

theorem gaussian_energy_steps (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (hd : 0 < δ) (ht : t ≤ T) {n : ℕ}
    (p : ℕ → TimeGrid s t) (W : ∀ j, Fin (p j).count → Ω → H)
    (B : ℕ → Ω → ℝ)
    (hg : ∀ j, CellGraph P F (p j) (W j))
    {C : ℝ} (hbd : ∀ j, pairedEnergy P K e R δ T (p j) (W j) ≤ C)
    (he : StepErrors P r γ K e R δ T X a n s t p B
      (fun j => projectionSum K e R δ T X (p j) (W j)) 0) :
    StepWitness P F r γ K e R δ T X a n s t := by
  have hu (j) := projection_energy (e:=e) (R:=R) sol hk hd ht (hg j)
  exact gaussian_steps sol hk hd ht p W B hg
    (uniform_ms (fun j => (hu j).1) (fun j => (hu j).2.trans (hbd j))) he

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
