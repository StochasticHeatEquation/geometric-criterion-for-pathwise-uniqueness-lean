import DS5GateInputs09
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
set_option maxHeartbeats 4700000
universe u
variable {L γ q b C : ℝ}


theorem actual_marked (i : Stable.Index) (hL : 0 < L)
    (hγ : 1/(i.val:ℝ) ≤ γ) (hγ' : γ < 1) (hj : i.val*γ < q) (hq : q < i.val)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
    ∃ d A₀ K₀ p₀ : ℝ, 0 < d ∧ 0 < A₀ ∧ 0 < K₀ ∧ 0 < p₀ ∧
    ∀ N : ℕ, 1 ≤ N → ∀ {h : ℝ}, h = b^N →
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {Q H K A : ℝ} (p : Trial P F Q H (powerIndex i.val γ + 1/2) K A h)
      {μ : State} {X : Paths.Process Ω} {x : Paths.Field Ω}
      (D₀ : MarkedPRM i P F) (reg : Fixed i.val),
      A₀ ≤ A → SchemePath (.marked D₀) reg.scheme γ μ X x →
      Screen p X (powerIndex i.val γ) L b C N →
      Room reg (ξ₀ * h^(powerIndex i.val γ)) 1 →
      ((∀ᵐ z ∂P, ¬ 0 < p.w z) ∧
        (∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] w)) ∨
      ∃ hh : 0 < h,
      let s := p.t-h.toNNReal
      let G := clock F s (Real.toNNReal_pos.mpr hh)
      let D := markedAfter D₀ s (Real.toNNReal_pos.mpr hh) p.x
      let ξ := reg.ξ / h^(powerIndex i.val γ)
      let V := (fun y => p.x + Real.sqrt h*y) ⁻¹' reg.A
      ∃ (hp : 0 < ξ) (ha : OrdConnected V) (bv : Bornology.IsBounded V)
        (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
        (K' : Laws MarkedData) (_ : IsMarkovKernel K') (f : Reader MarkedData) (g : Ω → State),
      RepresentsFamily (MarkedLaw.{0} (α:=i) (marked_reg i ξ hp V ha bv) γ) ρ K' f ∧
      MarkedRestart.{u} i ρ f ∧ Measurable[G 0] g ∧ (∀ᵐ z ∂P, g z ∈ Local18.box L) ∧
      (∀ z, 0 < p.w z → g z = focus h (powerIndex i.val γ) p.x (X s z)) ∧
      let field := rule (read f) g (fullArray D .all)
      let edit := DS5.Mass.marked D ε ξ γ field
      Paths.PredictableField G.predictable field ∧
      ∃ (ms : Measurable edit),
      let S := boxed edit ms
      supportedBox P S ∧
      ∃ (hf : ∀ᵐ z ∂P, IsFiniteMeasure (S z)) (hm : (∫⁻ z, S z univ ^ q ∂P) < ∞),
      ∀ (θ : Ω → Ω) (Δ : Ω → State)
        {Y : Paths.Process Ω} {v : Paths.Field Ω} {b₀ : ℝ≥0 → Ω → ℝ → ℝ}
        {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}
        (e : Response P G i.val γ S Y v b₀ J M),
      Compensated D (markedSlice (fun ω s y => b₀ s ω y) 0 1 univ) J →
      Tail.Jump Conv.basis D (Pair.heat 1 b₀) 0 1 univ M →
      (∀ {r : ℝ≥0}, r ≤ 1 → ∀ {φ}, IsTest φ →
        ∃ I, Compensated D (marked b₀ 1 (block 0 r φ)) I ∧
          ∀ᵐ ω ∂P, IntegrableOn (drift Y φ ω) (Ioc (0:ℝ) (r:ℝ)) volume ∧
            pair (Y r ω) φ = 1/2 * (∫ x in Ioc (0:ℝ) (r:ℝ), drift Y φ ω x)
              + (I 1 ω + ∫ z, block 0 r φ z ∂S ω)) →
        (∀ᵐ z ∂P, (Δ z).toMeasure =
          restore h (powerIndex i.val γ + 1/2) p.x (Y 1 z).toMeasure) →
        (∀ᵐ z ∂P, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z) →
        Ticket p X θ Δ (.marked D₀) (powerIndex i.val γ) d K₀ p₀ ∧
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
  intro N hN h he Ω m P pr F rc fc Q H K A p μ X x D₀ reg cap sol screen room
  rcases fill_start sol screen with null|⟨g,mg,gbox,agree⟩
  · exact Or.inl ⟨null,null.mono fun _ h hw => False.elim (h hw)⟩
  have hh : 0 < h := he.symm ▸ pow_pos hb N
  have hu : h ≤ 1 := he.trans_le (pow_le_one₀ hb.le hb'.le)
  let s := p.t-h.toNNReal
  let G := clock F s (Real.toNNReal_pos.mpr hh)
  let D := markedAfter D₀ s (Real.toNNReal_pos.mpr hh) p.x
  let ξ := reg.ξ / h^(powerIndex i.val γ)
  have hg : G 0 = F (p.t-h.toNNReal) := at_zero F s _
  have m₀ : Measurable[G 0] g := hg.symm ▸ mg
  have hp : 0 < ξ := div_pos reg.pos (Real.rpow_pos_of_pos hh _)
  have bounds := room_at_scale p hh hu room
  obtain ⟨ha,bv⟩ := domain i reg hh p.x
  obtain ⟨⟨ρ,ip,K',mk,f,rep,restart⟩,src⟩ :=
    source ξ hp _ ha bv (bounds.2 i.property.2) bounds.1
  obtain ⟨pred,ms,fin,hs,_⟩ := src ρ K' f rep D g m₀ gbox
  have hpq : 1 < q := ((div_le_iff₀' (zero_lt_one.trans i.property.1)).mp hγ).trans_lt hj
  obtain ⟨supp,eq,mom⟩ := boxed_source ms (mark_carrier D ε ξ γ _) (ae_of_all _ fin) hpq hs
  refine Or.inr ⟨hh,hp,ha,bv,ρ,ip,K',mk,f,g,rep,restart,m₀,gbox,agree,pred,ms,supp,
    ae_of_all _ fin,mom,?_⟩
  intro θ Δ Y v b₀ J M e j k weak scale ord
  have stat := marked_statistics (p:=p) (D:=D) hg hh hγ hγ' hj hq
    (e.data (ae_of_all _ fin) mom) j k weak supp hs (eq.mono fun _ h _ => h) scale
  have res := gate N hN he p (D:=(.marked D₀)) (reg:=reg) (θ:=θ) cap sol screen stat ord
  exact ⟨res.1 (snapshot_of_restore (G:=G) (Y:=Y) (p:=p) hh (at_one p hh hu).le
    (e.adapted 1) scale),res.2⟩

#check @actual_marked
#print axioms actual_marked
end DS5.Gate09
