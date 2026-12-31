import Unified.L15Boundary.WitnessRadius
import Unified.L15Boundary.FiniteExperiments
import DS5GateGrid09
import DS5GateUniform09

/-! Apply the original rectangle theorem to the selected physical law.
Transfer the full grid, including the time and centre of every label.
One choice of the constants works at all smaller dyadic meshes. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Local16.Strong Unified.Theory07.Killing
open Unified.Local17.Physical (powerIndex)
open SHEUnified.BoundaryFive SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance)
open scoped NNReal ENNReal ProbabilityTheory
namespace SHEUnified.PairFive.Separate
universe u v w
set_option maxHeartbeats 3000000
variable {α γ k β c C L b h r H q ρ : ℝ} {N : ℕ}
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : State}

abbrev meshT {h : ℝ} (i : labels h) : ℝ≥0 := i.val.1.toNNReal

structure Weights (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (k β L b c C h : ℝ) (N : ℕ) (hh : 0 < h) where
  w : labels h → Ω → ℝ
  past : ∀ i, Measurable[F (meshT i - h.toNNReal)] (w i)
  bounds : ∀ i z, 0 ≤ w i z ∧ w i z ≤ h^(k+1/2)
  mean :
    letI : Fintype (labels h) := (finite_labels hh).fintype
    c ≤ ∫ z, ∑ i, w i z ∂P
  pack :
    letI : Fintype (labels h) := (finite_labels hh).fintype
    ∀ z e R, Real.sqrt h ≤ R → R ≤ 2 →
      (∑ i, if distance (fun j : labels h => j.val.1) (fun j => j.val.2) e i ≤ R
        then w i z else 0) ≤ C*R^β
  screen : ∀ j z, 0 < w j z →
    let V := X (meshT j-h.toNNReal) z
    RectangleScreen.zoom h k j.val.2 V ∈ RectangleScreen.box L ∧ ∀ i ≤ N,
      (b^i)^(-k) * Localized.heat V (127*b^i+h) j.val.2 ≤ C

open RectangleScreen (Label t x)
open DS5.Gate09 (cellEquiv)

omit [IsProbabilityMeasure P] in
theorem reindex_weights (hh : 0 < h) (v : Label h → Ω → ℝ)
    (past : ∀ i, Measurable[F (t i-h.toNNReal)] (v i))
    (bounds : ∀ i z, 0 ≤ v i z ∧ v i z ≤ h^(k+1/2))
    (mean : c ≤ ∫ z, ∑ i, v i z ∂P)
    (pack : ∀ z e R, Real.sqrt h ≤ R → R ≤ 2 →
      ∑ i ∈ Finset.univ.filter (fun i => RectangleScreen.d t x e i ≤ R), v i z ≤ C*R^β)
    (screen : ∀ j z, 0 < v j z →
      let V := X (t j-h.toNNReal) z
      RectangleScreen.zoom h k (x j) V ∈ RectangleScreen.box L ∧ ∀ i ≤ N,
        (b^i)^(-k) * Localized.heat V (127*b^i+h) (x j) ≤ C) :
    Nonempty (Weights P F X k β L b c C h N hh) := by
  let E := cellEquiv hh
  let _ : Fintype (labels h) := (finite_labels hh).fintype
  have time (i : Label h) : meshT (E i) = t i := Real.toNNReal_coe
  refine ⟨⟨fun i => v (E.symm i),?_,fun i => bounds (E.symm i),?_,?_,?_⟩⟩
  · intro i
    obtain ⟨j,rfl⟩ := E.surjective i
    rw [time,E.symm_apply_apply]
    exact past j
  · have eq : (fun z => ∑ i, v (E.symm i) z) = fun z => ∑ i, v i z := by
      funext z
      exact Equiv.sum_comp E.symm (fun i => v i z)
    exact mean.trans_eq (congrArg (fun f => ∫ z, f z ∂P) eq.symm)
  · intro z i R hl hu
    obtain ⟨j,rfl⟩ := E.surjective i
    apply le_trans _ (pack z j R hl hu)
    rw [Finset.sum_filter]
    apply le_of_eq
    symm
    apply Fintype.sum_equiv E
    intro l
    rw [E.symm_apply_apply]
    rfl
  · intro i z
    obtain ⟨j,rfl⟩ := E.surjective i
    rw [time,E.symm_apply_apply]
    exact screen j z

def UniformWeights (α γ β L b c C : ℝ) (μ : State) : Prop :=
  ∀ N : ℕ, 1 ≤ N → let h := b^N
    ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {U : Paths.Process Ω} {f : Paths.Field Ω} {Z : ClockRoot.Driver P F α}
        {reg : Fixed α},
        reg.ξ ≤ ξ₀ → Icc (-R) R ⊆ reg.A → SchemePath Z reg.scheme γ μ U f →
        ∀ hh : 0 < h, Nonempty (Weights P F U (power α γ) β L b c C h N hh)

theorem weights_of_paper (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    {K : Local17.Physical.Law} {Φ : State → ℝ} {G : Measure ℝ → ℝ}
    (paper : Group12.PaperWitness.{v} α γ K ρ Φ G)
    (hm : μ ≠ 0) (params : Schedule (power α γ) ρ r β H q) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ UniformWeights.{u} α γ β L b c C μ := by
  obtain ⟨law,_,_,common,_,_,agree,levels,prices⟩ := paper
  obtain ⟨hr,mf,h0,dom,unit,pos,eig,_,_,⟨C₀,h₀,main⟩,_⟩ := common
  obtain ⟨B,hB,fam⟩ := prices 128 le_rfl
  have ok : RootAux.Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  obtain ⟨L₀,hL₀,large⟩ := DotTakeover.Zoom.rectangle_weights_literal.{u,0}
    (G:=G) (C₀:=C₀) (C:=B) law mf h0 (fun ν => (dom ν).1) unit pos eig
    agree levels h₀ hB main fam ok hr.1 params.rho_lt params.strict params.lower params.upper hm
  refine ⟨L₀,hL₀,?_⟩
  intro L hL
  obtain ⟨b₀,hb₀,small⟩ := large L hL
  refine ⟨b₀,hb₀,?_⟩
  intro b hb le
  obtain ⟨c,C,hc,hC,all⟩ := small b hb le
  refine ⟨c,C,hc,hC,?_⟩
  intro N hN h
  obtain ⟨ξ₀,R,hξ,apply_at⟩ := all N hN
  refine ⟨ξ₀,R,hξ,?_⟩
  intro S ms Q ip F rc fc U f Z reg hξ' hR path hh
  obtain ⟨v,past,bounds,mean,pack,screen⟩ :=
    apply_at (hξ:=reg.pos) (ho:=reg.interval) (hbnd:=reg.bounded) (hf:=reg.full) hξ' hR path
  exact reindex_weights hh v past bounds mean pack screen

theorem selected_weights (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hm : μ ≠ 0) (params : Schedule (power α γ) (rhoOf ha hg) r β H q) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∃ j : ℕ, 0 < j ∧ s j < 1 ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ UniformWeights.{u} α γ β L (s j) c C μ := by
  obtain ⟨L₀,hL₀,all⟩ := weights_of_paper.{u,0} ha hg (selectSpectrum ha hg).witness hm params
  refine ⟨L₀,hL₀,?_⟩
  intro L hL
  obtain ⟨b₀,hb,step⟩ := all L hL
  have lim : Tendsto s atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨j,hj,hs⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (lim.eventually (gt_mem_nhds (lt_min hb one_pos)))).exists
  exact ⟨j,hj,(lt_min_iff.mp hs).2,step _ (s_pos j) (lt_min_iff.mp hs).1.le⟩

end SHEUnified.PairFive.Separate
