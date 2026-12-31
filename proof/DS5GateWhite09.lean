import DS5GateEquations09
import DS5FinalMoments

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex focus)
open Unified.Mild Unified.Gaussian Unified.Conv Unified.Stable
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group11 SHEUnified.Group11.Source
open G23.JointLaw (WhiteLaw MarkedLaw whiteRecord MarkedData)
open Group17.StableArray (fullArray)
open DotCM.Mix (restore supportedBox outputBound)
open DS5.Box DS5.Moments DS5.Results DS5.Accepted DS5.Freeze DS5.Gauss
open scoped NNReal ENNReal ProbabilityTheory Unified.Conv BoundedContinuousFunction Classical
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3200000
universe u
variable {L γ q b C : ℝ}

/-- Conditional on identifying the real edited difference as the normalized
    weak and mild response. All uniform moment constants are derived. -/
theorem uniform_white (hL : 0 < L)
    (hγ : 1/(2:ℝ) ≤ γ) (hγ' : γ < 1) (hj : 2*γ < q) (hq : q < 2)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) :
    ∃ ξ₀ d A₀ K₀ p₀ : ℝ, 0 < ξ₀ ∧ 0 < d ∧ 0 < A₀ ∧ 0 < K₀ ∧ 0 < p₀ ∧
    ∀ N : ℕ, 1 ≤ N → ∀ {h : ℝ}, h = b^N →
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {Q H K A : ℝ} (p : Trial P F Q H (powerIndex 2 γ + 1/2) K A h)
      {μ : State} {X : Paths.Process Ω} {x : Paths.Field Ω}
      (W₀ : WhiteNoise P F) (reg : Fixed 2) (θ : Ω → Ω) (Δ : Ω → State),
      A₀ ≤ A → SchemePath (.white W₀) reg.scheme γ μ X x →
      Screen p X (powerIndex 2 γ) L b C N →
      ∀ (G : Filtration ℝ≥0 m) [G.IsComplete P] [G.IsRightContinuous]
        (hg : G 0 = F (p.t-h.toNNReal)) (W : WhiteNoise P G)
        (ξ : ℝ) (hp : 0 < ξ) (room : Room reg (ξ₀ * h^(powerIndex 2 γ)) 1)
        (offset : ξ = reg.ξ/h^(powerIndex 2 γ))
        (ρ : Measure G23.JointLaw.WhiteData) (K' : Laws G23.JointLaw.WhiteData) [IsMarkovKernel K']
        (f : Reader G23.JointLaw.WhiteData) (rep : RepresentsFamily (WhiteLaw.{0} (white_reg ξ hp) γ) ρ K' f)
        (g : Ω → State) (mg : Measurable[G 0] g)
        (agree : ∀ z, 0 < p.w z → g z = focus h (powerIndex 2 γ) p.x (X (p.t-h.toNNReal) z))
        (outside : ∀ᵐ z ∂P, ¬ 0 < p.w z → g z ∈ Local18.box L)
        {S : Kernel Ω Z} {Y : Paths.Process Ω} {v : Paths.Field Ω}
        {b₀ : ℝ≥0 → Ω → ℝ → ℝ} {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space} {ι : Type*} [Countable ι] {basis₁ : HilbertBasis ι ℝ ℝ}
        (data : Moment.Data P G 2 γ q 1 S Y v b₀ J M)
        (j : Tail.Walsh W basis₁ data.coeff data.clock J)
        (k : Tail.Walsh W Conv.basis (Pair.heat_pred data.coeff 1)
          (Pair.heat_fin (by norm_num : (0:ℝ)<2) data.clock) M)
        (weak : Prefix S P Y 1 ((SHEUnified.Group11.Source.WhiteData.through W data.coeff data.energy).noise 1))
        (support : supportedBox P S),
      let bottom := rule (read f) g (whiteRecord W)
      let top := rule (read f) g (encode ∘ DS5.Mass.shiftedCode W)
      let edit := DS5.Mass.white ξ γ top
      (∀ᵐ z ∂P, ∀ᵐ r ∂area, fld bottom (z,r) ≤ fld top (z,r)) →
      (∀ᵐ z ∂P, 0 < p.w z → (S z).real univ = (edit z).real DS5.Mass.B) →
      (∀ᵐ z ∂P, (Δ z).toMeasure =
        restore h (powerIndex 2 γ + 1/2) p.x (Y 1 z).toMeasure) →
      (∀ᵐ z ∂P, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z) →
      (G 1 ≤ F p.t → Ticket p X θ Δ (.white W₀) (powerIndex 2 γ) d K₀ p₀) ∧
      ((∀ᵐ z ∂P, z ∈ selected p X θ Δ (.white W₀) (powerIndex 2 γ) d K₀ → θ z ≠ z → z ∈ p.cut) →
        ∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] w) := by
  have ad : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hγ,hγ'⟩
  obtain ⟨ξ₀,c,U,hξ,hc₀,_,source⟩ := DS5.Final.gaussian_moments.{u} hL hγ hγ' hj hq
  let cost := outputBound (Pair.price 1 2 γ q (Pair.whiteK q)) (ENNReal.ofReal U)
  have hn : 0 ≤ cost := by
    unfold cost outputBound
    exact le_trans ENNReal.toReal_nonneg (le_max_left _ _)
  obtain ⟨d,A₀,K₀,p₀,hd,hA,hK,ht,gate⟩ := uniform.{u} ad hj hq hb hb' hc hc₀ hn
  refine ⟨ξ₀,d,A₀,K₀,p₀,hξ,hd,hA,hK,ht,?_⟩
  intro N hN h hh Ω m P pr F rc fc Q H K A p μ X x W₀ reg θ Δ cap sol screen G fc' rc' hg W ξ hp room off ρ K' mk f rep g mg agree outside S Y v b₀ J M ι inst basis₁ data j k weak support bottom top edit cmp eq scale ord
  have pos : 0 < h := hh.symm ▸ pow_pos hb N
  have bounds := room_at_scale (k:=powerIndex 2 γ) (ξ₀:=ξ₀) p pos
    (hh.trans_le (pow_le_one₀ hb.le hb'.le)) room
  have smallξ : ξ ≤ ξ₀ := off.trans_le bounds.1
  have boxG : ∀ᵐ z ∂P, g z ∈ Local18.box L := by
    filter_upwards [physical_start screen,outside] with z hz ho
    by_cases hw : 0 < p.w z
    · rw [agree z hw]
      exact hz hw
    exact ho hw
  have src := (((source ξ hp smallξ).2 ρ K' f rep W g mg boxG).2 cmp).2.2
  have stat := white_statistics (W:=W) (basis₁:=basis₁) hg pos hγ hγ' hj hq data j k weak support src eq scale
  have bound := gate N hN hh p (D:=(.white W₀)) (reg:=reg) (θ:=θ) cap sol screen stat ord
  exact ⟨fun endTime => bound.1 (snapshot_of_restore (G:=G) (Y:=Y) (p:=p) pos endTime (data.adapted 1) scale),
    bound.2⟩

#check @uniform_white
#print axioms uniform_white
end DS5.Gate09
