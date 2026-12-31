import Unified.DotTakeover.RegularizedBoxCompact

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.RegularizedBox
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw)
open ClosedWindow (terminal WhiteTerminalLimit MarkedTerminalLimit)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob G23.JointLaw.Space.complete G23.JointLaw.Space.rc

/-- Uniform box return for all sufficiently small Gaussian regularizations,
with original open-entry constants 8,6,4 and no mass bound on the start.
The terminal-limit hypothesis is exactly the original unresolved dependency. -/
theorem white_uniform_regularized_box_return {γ b r L ε : ℝ}
    (ha : RootAux.Admissible 2 γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hr : 0 < r) (hL : 0 < L) (hε : 0 < ε)
    (power : WhitePowerEntry γ b (SHEClosed.Joint.scaling 2 γ) L ε r)
    (limit : WhiteTerminalLimit γ (1-b).toNNReal) :
    let k := SHEClosed.Joint.scaling 2 γ
    ∃ ξ0 : ℝ, 0 < ξ0 ∧ ∀ f : Fixed 2, f.ξ ≤ ξ0 →
      ∀ μ ∈ box L, ∀ Q : ProbabilityMeasure (Joint WhiteData), WhiteLaw.{0} f.regular γ μ Q →
      ENNReal.ofReal (4*b^r) ≤ (terminal (1-b).toNNReal Q).toMeasure (boxAt b k L) := by
  intro k
  have hbp : 0 < b := hb.1
  obtain ⟨M,hM,trunc⟩ := uniform_truncate (k:=k) hb hr hL hε
  obtain ⟨ξ0,hξ0,compact⟩ := white_compact_entry_from_terminal hb hM power limit
  refine ⟨ξ0,hξ0,?_⟩
  intro f hf μ hμ Q hQ
  let μ0 := truncate μ M
  obtain ⟨hμ0,hsupp,hTail⟩ := trunc μ hμ
  have hμ0' : μ0 ∈ supportBox (2*L) M := ⟨hμ0,
    (FiniteMeasure.null_iff_toMeasure_null _ _).mpr (ae_iff.mp hsupp)⟩
  obtain ⟨Qf,hQf,huQf,_,_⟩ := Strong.white_graph_family f ha
  have h6 := compact f hf μ0 hμ0' (Qf μ0) (hQf μ0)
  let starts : Bool → FM := fun i => if i then μ else μ0
  obtain ⟨S,_,W,X,u,hx,ho⟩ := Strong.white_common starts f ha
  let v := (1-b).toNNReal
  let z0 := fun w => zAt b k (X false v w)
  let z1 := fun w => zAt b k (X true v w)
  let y0 := fun w => yAt b k (X false v w)
  let y1 := fun w => yAt b k (X true v w)
  have he0 : (terminal v (Qf μ0)).toMeasure.real (entryAt b k L ε) =
      S.P.real {w | L⁻¹ < z0 w ∧ y0 w < L-2*ε} := by
    change (terminal v (Qf (starts false))).toMeasure.real _ = _
    rw [ClosedWindow.white_any_ambient ha huQf (hx false) v,
      physical_event (hx false).data.adapted v (entryAt_open hbp k L ε).measurableSet]
    rfl
  have he1 : (terminal v (Qf μ)).toMeasure.real (boxAt b k L) =
      S.P.real {w | L⁻¹ ≤ z1 w ∧ y1 w ≤ L} := by
    change (terminal v (Qf (starts true))).toMeasure.real _ = _
    rw [ClosedWindow.white_any_ambient ha huQf (hx true) v,
      physical_event (hx true).data.adapted v (boxAt_closed hbp k L).measurableSet]
    rfl
  have h6real := ENNReal.toReal_mono (measure_ne_top _ _) h6
  rw [ENNReal.toReal_ofReal (by positivity),← measureReal_def,he0] at h6real
  have hle : (starts false).toMeasure ≤ (starts true).toMeasure := truncate_le μ M
  have oz : ∀ᵐ w ∂S.P, z0 w ≤ z1 w := ho.mono fun w hw =>
    mul_le_mul_of_nonneg_left (HeatStart.mono _ (hw false true hle v) hbp 0) (Real.rpow_nonneg hbp.le _)
  have oy : ∀ᵐ w ∂S.P, y0 w ≤ y1 w := ho.mono fun w hw =>
    mul_le_mul_of_nonneg_left (HeatStart.mono _ (hw false true hle v) (by positivity : 0 < 128*b) 0) (Real.rpow_nonneg hbp.le _)
  have my0 : Measurable y0 := (yAt_cont hbp k).measurable.comp (((hx false).data.adapted v).mono (S.ℱ.le v) le_rfl)
  have my1 : Measurable y1 := (yAt_cont hbp k).measurable.comp (((hx true).data.adapted v).mono (S.ℱ.le v) le_rfl)
  obtain ⟨i0,e0⟩ := yAt_mean (dr:=.white W) (hx false) hb k
  obtain ⟨i1,e1⟩ := yAt_mean (dr:=.white W) (hx true) hb k
  change (∫ w, y0 w ∂S.P) = b^(-k)*HeatStart.evolve μ0 (1+127*b) 0 at e0
  change (∫ w, y1 w ∂S.P) = b^(-k)*HeatStart.evolve μ (1+127*b) 0 at e1
  have cost : ((∫ w, y1 w ∂S.P)-(∫ w, y0 w ∂S.P))/(2*ε) ≤ 2*b^r := by
    apply (div_le_iff₀ (show 0 < 2*ε by positivity)).mpr
    rw [e0,e1,← mul_sub]
    exact hTail.trans_eq (by ring)
  have ent := order_tail_probability (P:=S.P) (L:=L) hε my0 my1 i0 i1 oz oy
  have h4 : 4*b^r ≤ S.P.real {w | L⁻¹ ≤ z1 w ∧ y1 w ≤ L} := by
    linarith only [h6real,ent,cost]
  rw [huQf μ Q hQ,← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← measureReal_def,he1]
  exact h4

/-- Uniform box return for all sufficiently small Gaussian regularizations,
with original open-entry constants 8,6,4 and no mass bound on the start.
The terminal-limit hypothesis is exactly the original unresolved dependency. -/
theorem marked_uniform_regularized_box_return (δ : Stable.Index) {γ b r L ε : ℝ}
    (ha : RootAux.Admissible δ.val γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hr : 0 < r) (hL : 0 < L) (hε : 0 < ε)
    (power : MarkedPowerEntry δ γ b (SHEClosed.Joint.scaling δ.val γ) L ε r)
    (limit : MarkedTerminalLimit δ γ (1-b).toNNReal) :
    let k := SHEClosed.Joint.scaling δ.val γ
    ∃ ξ0 R0 : ℝ, 0 < ξ0 ∧ 0 < R0 ∧ ∀ f : Fixed δ.val, f.ξ ≤ ξ0 → Icc (-R0) R0 ⊆ f.A →
      ∀ μ ∈ box L, ∀ Q : ProbabilityMeasure (Joint MarkedData), MarkedLaw.{0} (α:=δ) f.regular γ μ Q →
      ENNReal.ofReal (4*b^r) ≤ (terminal (1-b).toNNReal Q).toMeasure (boxAt b k L) := by
  intro k
  have hbp : 0 < b := hb.1
  obtain ⟨M,hM,trunc⟩ := uniform_truncate (k:=k) hb hr hL hε
  obtain ⟨ξ0,R0,hξ0,hR0,compact⟩ := marked_compact_entry_from_terminal δ hb hM power limit
  refine ⟨ξ0,R0,hξ0,hR0,?_⟩
  intro f hf hInt μ hμ Q hQ
  let μ0 := truncate μ M
  obtain ⟨hμ0,hsupp,hTail⟩ := trunc μ hμ
  have hμ0' : μ0 ∈ supportBox (2*L) M := ⟨hμ0,
    (FiniteMeasure.null_iff_toMeasure_null _ _).mpr (ae_iff.mp hsupp)⟩
  obtain ⟨Qf,hQf,huQf,_,_⟩ := Strong.marked_graph_family δ f ha
  have h6 := compact f hf hInt μ0 hμ0' (Qf μ0) (hQf μ0)
  let starts : Bool → FM := fun i => if i then μ else μ0
  obtain ⟨S,_,J,X,u,hx,ho⟩ := Strong.marked_common starts δ f ha
  let v := (1-b).toNNReal
  let z0 := fun w => zAt b k (X false v w)
  let z1 := fun w => zAt b k (X true v w)
  let y0 := fun w => yAt b k (X false v w)
  let y1 := fun w => yAt b k (X true v w)
  have he0 : (terminal v (Qf μ0)).toMeasure.real (entryAt b k L ε) =
      S.P.real {w | L⁻¹ < z0 w ∧ y0 w < L-2*ε} := by
    change (terminal v (Qf (starts false))).toMeasure.real _ = _
    rw [ClosedWindow.marked_any_ambient ha huQf (hx false) v,
      physical_event (hx false).data.adapted v (entryAt_open hbp k L ε).measurableSet]
    rfl
  have he1 : (terminal v (Qf μ)).toMeasure.real (boxAt b k L) =
      S.P.real {w | L⁻¹ ≤ z1 w ∧ y1 w ≤ L} := by
    change (terminal v (Qf (starts true))).toMeasure.real _ = _
    rw [ClosedWindow.marked_any_ambient ha huQf (hx true) v,
      physical_event (hx true).data.adapted v (boxAt_closed hbp k L).measurableSet]
    rfl
  have h6real := ENNReal.toReal_mono (measure_ne_top _ _) h6
  rw [ENNReal.toReal_ofReal (by positivity),← measureReal_def,he0] at h6real
  have hle : (starts false).toMeasure ≤ (starts true).toMeasure := truncate_le μ M
  have oz : ∀ᵐ w ∂S.P, z0 w ≤ z1 w := ho.mono fun w hw =>
    mul_le_mul_of_nonneg_left (HeatStart.mono _ (hw false true hle v) hbp 0) (Real.rpow_nonneg hbp.le _)
  have oy : ∀ᵐ w ∂S.P, y0 w ≤ y1 w := ho.mono fun w hw =>
    mul_le_mul_of_nonneg_left (HeatStart.mono _ (hw false true hle v) (by positivity : 0 < 128*b) 0) (Real.rpow_nonneg hbp.le _)
  have my0 : Measurable y0 := (yAt_cont hbp k).measurable.comp (((hx false).data.adapted v).mono (S.ℱ.le v) le_rfl)
  have my1 : Measurable y1 := (yAt_cont hbp k).measurable.comp (((hx true).data.adapted v).mono (S.ℱ.le v) le_rfl)
  obtain ⟨i0,e0⟩ := yAt_mean (dr:=.marked J) (hx false) hb k
  obtain ⟨i1,e1⟩ := yAt_mean (dr:=.marked J) (hx true) hb k
  change (∫ w, y0 w ∂S.P) = b^(-k)*HeatStart.evolve μ0 (1+127*b) 0 at e0
  change (∫ w, y1 w ∂S.P) = b^(-k)*HeatStart.evolve μ (1+127*b) 0 at e1
  have cost : ((∫ w, y1 w ∂S.P)-(∫ w, y0 w ∂S.P))/(2*ε) ≤ 2*b^r := by
    apply (div_le_iff₀ (show 0 < 2*ε by positivity)).mpr
    rw [e0,e1,← mul_sub]
    exact hTail.trans_eq (by ring)
  have ent := order_tail_probability (P:=S.P) (L:=L) hε my0 my1 i0 i1 oz oy
  have h4 : 4*b^r ≤ S.P.real {w | L⁻¹ ≤ z1 w ∧ y1 w ≤ L} := by
    linarith only [h6real,ent,cost]
  rw [huQf μ Q hQ,← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← measureReal_def,he1]
  exact h4

end Unified.DotTakeover.RegularizedBox
#print axioms Unified.DotTakeover.RegularizedBox.white_uniform_regularized_box_return
#print axioms Unified.DotTakeover.RegularizedBox.marked_uniform_regularized_box_return
#check @Unified.DotTakeover.RegularizedBox.white_uniform_regularized_box_return
#check @Unified.DotTakeover.RegularizedBox.marked_uniform_regularized_box_return
