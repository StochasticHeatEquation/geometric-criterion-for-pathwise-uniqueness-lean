import L13Defect

/- Construct the stochastic error recursion directly from the spatial
   Euler update and the defect computed at the exact solution. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace OrderChain.Stability
open OrderChain.Smooth (Frame)
open OrderChain.Rank (H act)
open OrderChain.Coordinate (inc term term_ae)
set_option maxHeartbeats 700000

scoped instance : MeasurableSpace H := borel H
scoped instance : BorelSpace H := ⟨rfl⟩
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {L : ℝ}

lemma lp_bound {X Y : Ω → H} (hL : 0 ≤ L) (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (hb : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ L * ‖X ω‖) :
    ‖hy.toLp _‖ ≤ L * ‖hx.toLp _‖ := by
  have h : ‖hy.toLp _‖ ≤ ‖L • hx.toLp _‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hb,hx.coeFn_toLp,hy.coeFn_toLp,Lp.coeFn_smul L (hx.toLp _)]
      with ω hw h1 h2 h3
    rw [h2,h3,Pi.smul_apply,h1,norm_smul,Real.norm_of_nonneg hL]
    exact hw
  rwa [norm_smul,Real.norm_of_nonneg hL] at h

variable (R : Frame) {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    (W : SheTheorem.WhiteNoise P F) {s t : ℝ≥0}

def past (S : H →L[ℝ] H) (x v : Ω → H) (ω : Ω) := S (x ω - v ω)

def Centered (F : Filtration ℝ≥0 m) (s : ℝ≥0) (P : Measure Ω) (r : Ω → H) : Prop :=
  ∀ y : Ω → H, Measurable[F s] y → MemLp y 2 P → ∫ ω, ⟪y ω,r ω⟫ ∂P = 0

structure Data (R : Frame) (W : SheTheorem.WhiteNoise P F)
    (s t : ℝ≥0) (S : H →L[ℝ] H) (G : Ω → Fin R.width → ℝ → ℝ)
    (L : ℝ) (x x' a v v' : Ω → H) : Prop where
  step : s ≤ t
  contract : ∀ y, ‖S y‖ ≤ ‖y‖
  nonneg : 0 ≤ L
  meas : ∀ᵐ ω ∂P, ∀ i, Measurable (G ω i)
  bound : ∀ᵐ ω ∂P, ∀ i y, |G ω i y| ≤ L
  pred : Measurable[F s] (x-v)
  adapted : ∀ i, Measurable[F s] (coef R S G x v i)
  update : ∀ᵐ ω ∂P, x' ω = S (act (multiplier R W G s t ω) (x ω)) + a ω
  centered : Centered F s P (defect R W S G s t a v v')

variable {R W} {S : H →L[ℝ] H} {G : Ω → Fin R.width → ℝ → ℝ}
  {x x' a v v' : Ω → H}

theorem actual_bound (c : Data R W s t S G L x x' a v v')
    (hd : MemLp (x-v) 2 P) (hd' : MemLp (x'-v') 2 P)
    (hr : MemLp (defect R W S G s t a v v') 2 P) :
    ‖hd'.toLp _‖ ^ 2 ≤ (1 + rate R L * ((t:ℝ)-s)) * ‖hd.toLp _‖ ^ 2 +
      2 * ‖hr.toLp _‖ ^ 2 := by
  have hp : Measurable[F s] (past S x v) := S.continuous.measurable.comp c.pred
  have hb : ∀ᵐ ω ∂P, ‖past S x v ω‖ ≤ 1 * ‖(x-v) ω‖ :=
    ae_of_all _ fun ω => by rw [one_mul]; exact c.contract _
  have hm : MemLp (past S x v) 2 P :=
    hd.of_le_mul ((hp.mono (F.le _) le_rfl).aestronglyMeasurable) hb
  have hc (i : Fin R.width) : ∀ᵐ ω ∂P, ‖coef R S G x v i ω‖ ≤ L * ‖(x-v) ω‖ := by
    filter_upwards [c.meas,c.bound] with ω h1 h2
    exact (c.contract _).trans (act_norm (h1 i) c.nonneg (h2 i) _)
  have hq (i) : MemLp (coef R S G x v i) 2 P :=
    hd.of_le_mul (((c.adapted i).mono (F.le _) le_rfl).aestronglyMeasurable) (hc i)
  let u := fun i => term R W i c.step (coef R S G x v i) (c.adapted i) (hq i)
  have he : hd'.toLp _ = hm.toLp _ + (∑ i, u i) + hr.toLp _ := by
    apply Lp.ext
    filter_upwards [hd'.coeFn_toLp,hm.coeFn_toLp,hr.coeFn_toLp,
      Lp.coeFn_add (hm.toLp _ + ∑ i, u i) (hr.toLp _),Lp.coeFn_add (hm.toLp _) (∑ i, u i),
      Lp.coeFn_fun_finsetSum Finset.univ u,
      ae_all_iff.mpr fun i => term_ae R W i c.step (c.adapted i) (hq i),
      c.update,c.meas,c.bound] with ω hz h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    rw [hz,h₃,Pi.add_apply,h₄,Pi.add_apply,h₁,h₂,h₅,Pi.sub_apply]
    have hi (i) : u i ω = inc R W i s t ω • coef R S G x v i ω := h₆ i
    simp_rw [hi]
    exact decompose R W S ω h₈ h₉ h₇
  have hz : ⟪hm.toLp _,hr.toLp _⟫ = 0 := by
    rw [L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (c.centered _ hp hm)
    filter_upwards [hm.coeFn_toLp,hr.coeFn_toLp] with ω h₁ h₂
    rw [h₁,h₂]
  apply cell_bound R W
  exact ⟨c.step,past S x v,hp,hm,by simpa using lp_bound zero_le_one hd hm hb,
    coef R S G x v,c.adapted,hq,fun i => lp_bound c.nonneg hd (hq i) (hc i),he,hz⟩

end OrderChain.Stability
#check OrderChain.Stability.actual_bound
#print axioms OrderChain.Stability.actual_bound
