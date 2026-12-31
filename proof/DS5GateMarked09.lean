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
theorem uniform_marked (i : Stable.Index) (hL : 0 < L)
    (hγ : 1/(i.val:ℝ) ≤ γ) (hγ' : γ < 1) (hj : i.val*γ < q) (hq : q < i.val)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
    ∃ d A₀ K₀ p₀ : ℝ, 0 < d ∧ 0 < A₀ ∧ 0 < K₀ ∧ 0 < p₀ ∧
    ∀ N : ℕ, 1 ≤ N → ∀ {h : ℝ}, h = b^N →
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {Q H K A : ℝ} (p : Trial P F Q H (powerIndex i.val γ + 1/2) K A h)
      {μ : State} {X : Paths.Process Ω} {x : Paths.Field Ω}
      (D₀ : MarkedPRM i P F) (reg : Fixed i.val) (θ : Ω → Ω) (Δ : Ω → State),
      A₀ ≤ A → SchemePath (.marked D₀) reg.scheme γ μ X x →
      Screen p X (powerIndex i.val γ) L b C N →
      ∀ (G : Filtration ℝ≥0 m) [G.IsComplete P] [G.IsRightContinuous]
        (hg : G 0 = F (p.t-h.toNNReal)) (D : MarkedPRM i P G)
        (ξ : ℝ) (hp : 0 < ξ) (room : Room reg (ξ₀ * h^(powerIndex i.val γ)) 1)
        (offset : ξ = reg.ξ/h^(powerIndex i.val γ))
        (A' : Set ℝ) (ha' : OrdConnected A') (hbnd : Bornology.IsBounded A')
        (scaled : A' = (fun y => p.x + Real.sqrt h*y) ⁻¹' reg.A)
        (ρ : Measure MarkedData) (K' : Laws MarkedData) [IsMarkovKernel K'] (f : Reader MarkedData)
        (rep : RepresentsFamily (MarkedLaw.{0} (α:=i) (marked_reg i ξ hp A' ha' hbnd) γ) ρ K' f)
        (g : Ω → State) (mg : Measurable[G 0] g)
        (agree : ∀ z, 0 < p.w z → g z = focus h (powerIndex i.val γ) p.x (X (p.t-h.toNNReal) z))
        (outside : ∀ᵐ z ∂P, ¬ 0 < p.w z → g z ∈ Local18.box L)
        {S : Kernel Ω Z} {Y : Paths.Process Ω} {v : Paths.Field Ω}
        {b₀ : ℝ≥0 → Ω → ℝ → ℝ} {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}
        (data : Moment.Data P G i.val γ q 1 S Y v b₀ J M)
        (j : Compensated D (markedSlice (fun ω s y => b₀ s ω y) 0 1 univ) J)
        (k : Tail.Jump Conv.basis D (Pair.heat 1 b₀) 0 1 univ M)
        (weak : ∀ {r : ℝ≥0}, r ≤ 1 → ∀ {φ}, IsTest φ →
          ∃ I, Compensated D (marked b₀ 1 (block 0 r φ)) I ∧
            ∀ᵐ ω ∂P, IntegrableOn (drift Y φ ω) (Ioc (0:ℝ) (r:ℝ)) volume ∧
              pair (Y r ω) φ = 1/2 * (∫ x in Ioc (0:ℝ) (r:ℝ), drift Y φ ω x)
                + (I 1 ω + ∫ z, block 0 r φ z ∂S ω))
        (support : supportedBox P S),
      let field := rule (read f) g (fullArray D .all)
      let edit := DS5.Mass.marked D ε ξ γ field
      (∀ᵐ z ∂P, 0 < p.w z → (S z).real univ = (edit z).real DS5.Mass.B) →
      (∀ᵐ z ∂P, (Δ z).toMeasure =
        restore h (powerIndex i.val γ + 1/2) p.x (Y 1 z).toMeasure) →
      (∀ᵐ z ∂P, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z) →
      (G 1 ≤ F p.t → Ticket p X θ Δ (.marked D₀) (powerIndex i.val γ) d K₀ p₀) ∧
      ((∀ᵐ z ∂P, z ∈ selected p X θ Δ (.marked D₀) (powerIndex i.val γ) d K₀ → θ z ≠ z → z ∈ p.cut) →
        ∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] w) := by
  have ad : RootAux.Admissible i.val γ := ⟨i.property.1,i.property.2.le,hγ,hγ'⟩
  obtain ⟨ξ₀,hξ,small⟩ := DS5.Final.stable_moments.{u} i hL hγ hγ' hj hq
  refine ⟨ξ₀,hξ,?_⟩
  filter_upwards [small] with ε hε
  obtain ⟨he,c,U,hc₀,_,source⟩ := hε
  let cost := outputBound (Pair.price 1 i.val γ q (Pair.jumpK i q)) (ENNReal.ofReal U)
  have hn : 0 ≤ cost := by
    unfold cost outputBound
    exact le_trans ENNReal.toReal_nonneg (le_max_left _ _)
  obtain ⟨d,A₀,K₀,p₀,hd,hA,hK,ht,gate⟩ := uniform.{u} ad hj hq hb hb' hc hc₀ hn
  refine ⟨he,d,A₀,K₀,p₀,hd,hA,hK,ht,?_⟩
  intro N hN h hh Ω m P pr F rc fc Q H K A p μ X x D₀ reg θ Δ cap sol screen G fc' rc' hg D ξ hp room off A' ha' hbnd areaEq ρ K' mk f rep g mg agree outside S Y v b₀ J M data j k weak support field edit eq scale ord
  have pos : 0 < h := hh.symm ▸ pow_pos hb N
  have bounds := room_at_scale (k:=powerIndex i.val γ) (ξ₀:=ξ₀) p pos
    (hh.trans_le (pow_le_one₀ hb.le hb'.le)) room
  have smallξ : ξ ≤ ξ₀ := off.trans_le bounds.1
  have space : spaceBox ⊆ A' := by
    rw [areaEq]
    exact bounds.2 i.property.2
  have boxG : ∀ᵐ z ∂P, g z ∈ Local18.box L := by
    filter_upwards [physical_start screen,outside] with z hz ho
    by_cases hw : 0 < p.w z
    · rw [agree z hw]
      exact hz hw
    exact ho hw
  have src := ((source ξ hp A' ha' hbnd space smallξ).2 ρ K' f rep D g mg boxG).2.2.2.1
  have stat := marked_statistics (D:=D) hg pos hγ hγ' hj hq data j k weak support src eq scale
  have bound := gate N hN hh p (D:=(.marked D₀)) (reg:=reg) (θ:=θ) cap sol screen stat ord
  exact ⟨fun endTime => bound.1 (snapshot_of_restore (G:=G) (Y:=Y) (p:=p) pos endTime (data.adapted 1) scale),
    bound.2⟩

#check @uniform_marked
#print axioms uniform_marked
end DS5.Gate09
