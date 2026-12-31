import SinglePower
import Unified.RebaseLaw

/- The original state-only marginal problem is left to Foundation.
The transfer below only needs its event-wise transition identity at
constant stopping times. It applies to unbounded Bochner integrable
observables, including the product of two zoom observables. -/
open MeasureTheory Set Filter Unified SheTheorem SHEClosed.Joint SHEClosed.Actual
  SHEClosed.Conditional ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {K : Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)} {X : Paths.Process Ω}
    {f : FiniteMeasure ℝ → ℝ} {s t : ℝ≥0} {h q k C : ℝ}

theorem eventProjection (ad : Adapted F X) (tr : Shift.Transition P F X t K)
    (mf : Measurable f) (i : Integrable (fun w => f (X (s+t) w)) P)
    {E : Set Ω} (me : MeasurableSet[F s] E) :
    IntegrableOn (fun w => ∫ ν, f ν ∂K (X s w)) E P ∧
    (∫ w in E, ∫ ν, f ν ∂K (X s w) ∂P) = ∫ w in E, f (X (s+t) w) ∂P := by
  have a : Measurable (X s) := ad.measurable
  have b : Measurable (X (s+t)) := ad.measurable
  have e : (P.restrict E).map (X (s+t)) = ((P.restrict E).map (X s)).bind K :=
    tr (τ:=fun _ => s) (isStoppingTime_const F s) E (by
      rw [IsStoppingTime.measurableSpace_const]
      exact me)
  have j : Integrable f ((P.restrict E).map (X (s+t))) :=
    (integrable_map_measure mf.aestronglyMeasurable b.aemeasurable).mpr i.integrableOn
  let L := Kernel.const Unit ((P.restrict E).map (X s))
  have d : (K ∘ₖ L) () = (P.restrict E).map (X (s+t)) :=
    (Kernel.comp_apply K L ()).trans e.symm
  have j' : Integrable f ((K ∘ₖ L) ()) := d.symm ▸ j
  have k' : Integrable (fun μ => ∫ ν, f ν ∂K μ) ((P.restrict E).map (X s)) := j'.integral_comp
  refine ⟨k'.comp_measurable a,?_⟩
  have mm : StronglyMeasurable (fun μ => ∫ ν, f ν ∂K μ) := mf.stronglyMeasurable.integral_kernel
  rw [← integral_map a.aemeasurable mm.aestronglyMeasurable,
    ← integral_map b.aemeasurable mf.aestronglyMeasurable,← d,Kernel.integral_comp j']
  rfl

theorem kernelProjection [IsProbabilityMeasure P] (ad : Adapted F X)
    (tr : Shift.Transition P F X t K)
    (mf : Measurable f) (i : Integrable (fun w => f (X (s+t) w)) P) :
    P[fun w => f (X (s+t) w) | F s] =ᵐ[P] fun w => ∫ ν, f ν ∂K (X s w) := by
  have mm : StronglyMeasurable (fun μ => ∫ ν, f ν ∂K μ) := mf.stronglyMeasurable.integral_kernel
  exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le _) i
    (fun _ me _ => (eventProjection ad tr mf i me).1)
    (fun _ me _ => (eventProjection ad tr mf i me).2) (mm.comp_measurable (ad s)).aestronglyMeasurable).symm

theorem futureProjection [IsProbabilityMeasure P] (ad : Adapted F X) {a d : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (tr : Shift.Transition P F X d.toNNReal K)
    (mf : Measurable f) (i : Integrable (fun w => f (X (a+d).toNNReal w)) P) :
    P[fun w => f (X (a+d).toNNReal w) | F a.toNNReal] =ᵐ[P]
      fun w => ∫ ν, f ν ∂K (X a.toNNReal w) := by
  rw [Real.toNNReal_add ha hd] at i ⊢
  exact kernelProjection ad tr mf i

variable {μ : FiniteMeasure ℝ}

theorem probeIntegrable (mom : smoothedPowers P μ X k q C) (T : ℝ≥0) (hh : 0 < h) (x : ℝ) :
    Integrable (fun w => probePower h k h x q (X T w)) P := by
  let r : ℝ := T+h
  have hp : (T:ℝ) < r := lt_add_of_pos_right _ hh
  have pr := (NNReal.coe_nonneg T).trans_lt hp
  have i := (mom T r hp x).1
  rw [show r-T=h by unfold r; ring] at i
  let c := h^(-k) * r^k
  have eq (ν : FiniteMeasure ℝ) :
      c^q * probePower r k h x q ν = probePower h k h x q ν := by
    unfold probePower c
    rw [← Real.mul_rpow (by positivity) (mul_nonneg (by positivity) (HeatStart.nonneg _ _ _)),
      ← mul_assoc,mul_assoc (h^(-k)),← Real.rpow_add pr,add_neg_cancel,Real.rpow_zero,mul_one]
  exact (i.const_mul (c^q)).congr (Eventually.of_forall fun w => eq _)

noncomputable def kernelPower (K : Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ))
    (k q C h : ℝ) : Prop :=
  ∀ μ x, Integrable (probePower h k h x q) (K μ) ∧
    (∫ ν, probePower h k h x q ν ∂K μ) ≤ powerFactor k q C * (1+probePower (4*h) k (4*h) x q μ)

theorem quarterMap (ad : Adapted F X) (mom : smoothedPowers P μ X k q C)
    (hh : 0 < h) (e : P.map (X (3*h).toNNReal) = K μ) (x : ℝ) :
    Integrable (probePower h k h x q) (K μ) ∧
    (∫ ν, probePower h k h x q ν ∂K μ) ≤ powerFactor k q C * (1+probePower (4*h) k (4*h) x q μ) := by
  obtain ⟨i,b⟩ := probeAtQuarter mom hh x
  have mf := probeMeas hh h k x q
  rw [← e,integrable_map_measure mf.aestronglyMeasurable ad.measurable.aemeasurable,
    integral_map ad.measurable.aemeasurable mf.aestronglyMeasurable]
  exact ⟨i,b⟩

theorem powerOfKernels [IsProbabilityMeasure P] (ad : Adapted F X) (mom : smoothedPowers P μ X k q C)
    (law : ∀ h : ℝ, 0 < h → ∃ K, Shift.Transition P F X (3*h).toNNReal K ∧ kernelPower K k q C h) :
    backwardPower P F X k q (powerFactor k q C) := by
  intro a h x ha hh
  obtain ⟨K,tr,e⟩ := law h hh
  have i := probeIntegrable mom (a+3*h).toNNReal hh x
  have proj := futureProjection ad ha (by positivity : 0 ≤ 3*h) tr (probeMeas hh h k x q) i
  exact ⟨i,proj.mono fun w hw => hw.trans_le (e (X a.toNNReal w) x).2⟩


universe v

/-- Deterministic terminal-law realization. The witnessing spaces need
not coincide with each other or with the original filtered space. -/
noncomputable def whiteOutput (γ : ℝ) (t : ℝ≥0)
    (K : Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)) : Prop :=
  ∀ μ : FiniteMeasure ℝ, (μ = 0 ∧ K μ = Measure.dirac 0) ∨
    ∃ (S : Type v) (_ : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace S)) (_ : G.IsRightContinuous)
      (_ : G.IsComplete Q) (W : WhiteNoise Q G) (Y : Paths.Process S) (u : Paths.Field S),
      Gaussian.WeakSolution W γ μ Y u ∧ Q.map (Y t) = K μ

noncomputable def jumpOutput (a : Stable.Index) (γ : ℝ) (t : ℝ≥0)
    (K : Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)) : Prop :=
  ∀ μ : FiniteMeasure ℝ, (μ = 0 ∧ K μ = Measure.dirac 0) ∨
    ∃ (S : Type v) (_ : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace S)) (_ : G.IsRightContinuous)
      (_ : G.IsComplete Q) (D : Stable.MarkedPRM a Q G) (Y : Paths.Process S) (u : Paths.Field S),
      Stable.LocalWeakSolution D γ μ Y u ∧ Q.map (Y t) = K μ

theorem probeZero (hq : 0 < q) (hc : 0 ≤ C) (hh : 0 < h) (k x : ℝ) :
    Integrable (probePower h k h x q) (Measure.dirac (0 : FiniteMeasure ℝ)) ∧
    (∫ ν, probePower h k h x q ν ∂Measure.dirac (0 : FiniteMeasure ℝ)) ≤
      powerFactor k q C * (1+probePower (4*h) k (4*h) x q 0) := by
  have hm := probeMeas hh h k x q
  refine ⟨integrable_dirac' hm.stronglyMeasurable (by finiteness),?_⟩
  rw [integral_dirac' _ _ hm.stronglyMeasurable]
  simp only [probePower,HeatStart.evolve,FiniteMeasure.toMeasure_zero,integral_zero_measure,
    mul_zero,Real.zero_rpow hq.ne']
  unfold powerFactor
  positivity

variable {a : Stable.Index} {γ : ℝ}

theorem whiteOutputPower (law : whiteOutput.{v} γ (3*h).toNNReal K)
    (hh : 0 < h) (hq : 1 ≤ q) : kernelPower K (scaling 2 γ) q (whiteBound γ q) h := by
  intro ν x
  rcases law ν with ⟨rfl,z⟩|⟨S,mS,Q,pQ,G,r,c,W,Y,u,sol,e⟩
  · rw [z]
    exact probeZero (zero_lt_one.trans_le hq) ENNReal.toReal_nonneg hh _ _
  exact quarterMap sol.paths.adapted (gaussianPowers sol hq) hh e x

theorem jumpOutputPower (law : jumpOutput.{v} a γ (3*h).toNNReal K)
    (hh : 0 < h) (hq : 1 ≤ q) (hlt : q < a.val) :
    kernelPower K (scaling a.val γ) q (jumpBound a γ q) h := by
  intro ν x
  rcases law ν with ⟨rfl,z⟩|⟨S,mS,Q,pQ,G,r,c,D,Y,u,sol,e⟩
  · rw [z]
    exact probeZero (zero_lt_one.trans_le hq) ENNReal.toReal_nonneg hh _ _
  exact quarterMap sol.paths.adapted (stablePowers sol hq hlt) hh e x

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {D : Stable.MarkedPRM a P F} {u : Paths.Field Ω}

theorem gaussianBackwardPower (sol : Gaussian.Solution W γ μ X u) (hq : 1 ≤ q)
    (law : ∀ t : ℝ≥0, 0 < t → ∃ K, IsMarkovKernel K ∧
      Shift.WhiteMarginal Ω γ t K ∧ whiteOutput.{v} γ t K) :
    backwardPower P F X (scaling 2 γ) q (powerFactor (scaling 2 γ) q (whiteBound γ q)) := by
  apply powerOfKernels sol.paths.adapted (gaussianPowers sol.weakSolution hq)
  intro h hh
  obtain ⟨K,mk,b,r⟩ := law (3*h).toNNReal (Real.toNNReal_pos.mpr (by positivity))
  exact ⟨K,(Shift.white_start_iff.mp sol).2.transition b,whiteOutputPower r hh hq⟩

theorem stableBackwardPower (sol : Stable.LocalSolution D γ μ X u) (hq : 1 ≤ q) (hlt : q < a.val)
    (law : ∀ t : ℝ≥0, 0 < t → ∃ K, IsMarkovKernel K ∧
      Shift.JumpMarginal Ω a γ t K ∧ jumpOutput.{v} a γ t K) :
    backwardPower P F X (scaling a.val γ) q (powerFactor (scaling a.val γ) q (jumpBound a γ q)) := by
  apply powerOfKernels sol.paths.adapted (stablePowers sol.weakSolution hq hlt)
  intro h hh
  obtain ⟨K,mk,b,r⟩ := law (3*h).toNNReal (Real.toNNReal_pos.mpr (by positivity))
  exact ⟨K,(Shift.jump_start_iff.mp sol).2.transition b,jumpOutputPower r hh hq hlt⟩

end CriticalGeometry
