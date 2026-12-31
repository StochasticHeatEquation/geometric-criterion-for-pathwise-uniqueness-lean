import TriHeatMild

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
variable {f g : ScalarField Ω} {S : ℝ≥0} {η : ℝ}

open scoped RealInnerProductSpace
variable {R : ℝ≥0} {W : WhiteNoise P F}

theorem time_le (hSR : S ≤ R) : Clock.spaceTime S ≤ Clock.spaceTime R := by
  rw [← ClockRoot.restrict_lt hSR]
  exact Measure.restrict_le_self

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem short_field (hf : Group16Stop.FieldL2 P F R f) (hSR : S ≤ R) :
    Group16Stop.FieldL2 P F S f :=
  ⟨hf.pred,hf.mem.mono fun _ hx => hx.mono_measure (time_le hSR)⟩

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem Weighted.short (hf : Weighted P F R η f) (hSR : S ≤ R) : Weighted P F S η f := by
  refine ⟨hf.1,ne_top_of_le_ne_top hf.2 ?_⟩
  exact ENNReal.rpow_le_rpow (lintegral_mono fun _ =>
    lintegral_mono' (time_le hSR) le_rfl) (by norm_num : (0:ℝ) ≤ 1/2)

theorem early_atom (hSR : S ≤ R) {A : Restrict.Reader} (ha : Restrict.Cut S (fun _ => 1) A)
    (t : ℝ≥0) (y : ℝ) : A (Conv.atom R t y) = Conv.atom S t y := by
  apply Lp.ext
  filter_upwards [ha (Conv.atom R t y),Conv.atom_ae R t y,Conv.atom_ae S t y] with z h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  by_cases h : z ∈ Restrict.strip S
  · rw [indicator_of_mem h,one_mul]
    have hz := h.1.2
    have hr := hz.trans_le (NNReal.coe_le_coe.mpr hSR)
    simp [hz,hr]
  rw [indicator_of_notMem h,zero_mul,ite_eq_right]
  exact fun e => h ⟨⟨lt_of_le_of_lt t.coe_nonneg e.1,e.2⟩,trivial⟩

theorem late_atom {t : ℝ≥0} (h : ¬ t ≤ S) (y : ℝ) : Conv.atom S t y = 0 := by
  apply Lp.ext
  filter_upwards [Conv.atom_ae S t y,Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))] with z hz he
  have hn : ¬ ((t:ℝ) < z.1 ∧ z.1 < (S:ℝ)) :=
    fun e => h (NNReal.coe_le_coe.mp (e.1.trans e.2).le)
  rw [hz,he,ite_eq_right hn]
  rfl

theorem input_cut (hSR : S ≤ R) {A : Restrict.Reader} (ha : Restrict.Cut S (fun _ => 1) A)
    (f : ScalarField Ω) (x : Conv.Space) :
    timeWindow 0 R (coord (A.adjoint x) (input R f)) =
      stopField (liftTime (fun _ => S)) (timeWindow 0 S (coord x (input S f))) := by
  funext t ω y
  have hh : ⟪A.adjoint x,input R f t ω y⟫ = ⟪x,input S f t ω y⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [input,Theory10.drive,Theory10.freeHeat]
    split
    · rw [map_smul,early_atom hSR ha]
    rw [map_zero]
  simp only [timeWindow,coord,hh,stopField,liftTime,mem_Ioc,WithTop.coe_le_coe]
  by_cases ht : t ≤ S
  · by_cases h0 : 0 < t <;> simp [ht,ht.trans hSR,h0]
  simp [ht,input,Theory10.drive,Theory10.freeHeat,late_atom ht]

theorem vector_cut (W : WhiteNoise P F) (hSR : S ≤ R) (hf : Group16Stop.FieldL2 P F R f)
    {A : Restrict.Reader} (ha : Restrict.Cut S (fun _ => 1) A) :
    ∀ᵐ ω ∂P, A (WalshLine.vector W R (input R f) R ω) =
      WalshLine.vector W S (input S f) S ω := by
  have hr : InputL2 P F R (input R f) := hf.drive_input _ (scalar_mul F 1)
  have hs : InputL2 P F S (input S f) := (short_field hf hSR).drive_input _ (scalar_mul F 1)
  have h (x : Conv.Space) : ∀ᵐ ω ∂P, ⟪x,A (WalshLine.vector W R (input R f) R ω)⟫ =
      ⟪x,WalshLine.vector W S (input S f) S ω⟫ := by
    have hx := hr.coord_mem (A.adjoint x)
    have hy := hs.coord_mem x
    filter_upwards [WalshLine.test W hr (A.adjoint x),WalshLine.test W hs x,
      WalshLine.stop_local W (hy.pred.timeWindow 0 S) (WalshLine.local_window hy)
        (hx.pred.timeWindow 0 R) (WalshLine.local_window hx)
        (σ:=fun _ => S) (isStoppingTime_const F S) (fun _ => hSR) (input_cut hSR ha f x)]
        with ω he hl hn
    rw [← ContinuousLinearMap.adjoint_inner_left,he,hl,
      WalshLine.scalar_eq W hx,WalshLine.scalar_eq W hy]
    exact congrArg (Real.sqrt 2 * ·) hn
  filter_upwards [ae_all_iff.mpr fun i => h (Conv.basis i)] with ω he
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,he i]

theorem vector_early (W : WhiteNoise P F) (hSR : S ≤ R) (hf : Group16Stop.FieldL2 P F R f) :
    ∀ᵐ ω ∂P, ⇑(WalshLine.vector W R (input R f) R ω) =ᵐ[Clock.spaceTime S]
      ⇑(WalshLine.vector W S (input S f) S ω) := by
  obtain ⟨A,ha⟩ := Restrict.make_cut S (fun _ => 1) measurable_const
    ⟨1,zero_le_one,fun _ _ => (abs_one (α:=ℝ)).le⟩
  filter_upwards [vector_cut W hSR hf ha] with ω he
  rw [← he,ClockRoot.strip_eq]
  apply (ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)).mpr
  filter_upwards [ha (WalshLine.vector W R (input R f) R ω)] with z hz
  intro hm
  rw [hz,indicator_of_mem (show z ∈ Restrict.strip S from hm),one_mul]

end SHEUnified.TriHeat
end
