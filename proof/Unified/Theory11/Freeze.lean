import Unified.Theory11.Restart

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

variable {r : Ω → ℝ≥0} {I : ℝ≥0 → Ω → ℝ} {Y : Ω → Path D}

variable {g : Ω × Point → ℝ}

/-- Stop a compensated process at a finite time, retaining the endpoint.
The canonical approximants can be stopped before taking the UCP limit. -/
theorem freeze_integral (hi : IsIntegral N (fun ω p => g (ω,p)) I)
    (h0 : ∀ z, z.2.1 = 0 → g z = 0) (r : Ω → ℝ≥0) :
    IsIntegral N (fun ω p => stopped (fun w => (r w : WithTop ℝ≥0)) g (ω,p))
      (fun t ω => I (min (r ω) t) ω) := by
  let u := trunc (exhaustion α) Nat.cast g
  let v := trunc (exhaustion α) Nat.cast (stopped (fun w => (r w : WithTop ℝ≥0)) g)
  have eq (n) (ω) (p : Point) :
      v n (ω,p) = {q : Point | q.1 ≤ r ω}.indicator (fun q => u n (ω,q)) p := by
    rcases eq_or_ne p.1 0 with hp|hp
    · have he := h0 (ω,p) hp
      simp [v,u,trunc,stopped,untilSet,indicator,he,hp]
    · have hh : (ω,p) ∈ untilSet (fun w => (r w : WithTop ℝ≥0)) ↔ p.1 ≤ r ω :=
        ⟨fun h => WithTop.coe_le_coe.mp h.2,fun h => ⟨pos_of_ne_zero hp,WithTop.coe_le_coe.mpr h⟩⟩
      by_cases hm : p ∈ (exhaustion α n).carrier
      · simp only [v,u,trunc,indicator_of_mem hm]
        by_cases hs : p.1 ≤ r ω
        · simp only [stopped,indicator_of_mem (hh.mpr hs),
            indicator_of_mem (show p ∈ {q : Point | q.1 ≤ r ω} from hs),indicator_of_mem hm]
        · simp only [stopped,indicator_of_notMem (mt hh.mp hs),
            indicator_of_notMem (show p ∉ {q : Point | q.1 ≤ r ω} from hs)]
          simp
      · simp [v,u,trunc,hm,indicator]
  have hv (n) (t : ℝ≥0) (ω) : N.value (v n) t ω = N.value (u n) (min (r ω) t) ω := by
    have hm : MeasurableSet {q : Point | q.1 ≤ r ω} := measurableSet_le measurable_fst measurable_const
    have he : {q : Point | q.1 ≤ r ω} ∩ {q : Point | q.1 ≤ t} =
        {q : Point | q.1 ≤ min (r ω) t} := by ext; simp [le_min_iff]
    unfold MarkedPRM.value raw
    simp_rw [eq]
    rw [integral_indicator hm,integral_indicator hm,Measure.restrict_restrict hm,
      Measure.restrict_restrict hm,he]
  apply (N.canonical_iff _ _).mp
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((N.canonical_iff g I).mpr hi T ε hε) (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  rintro ω ⟨t,ht,he⟩
  exact ⟨min (r ω) t,(min_le_right _ _).trans ht,by rw [← hv n t ω]; exact he⟩

theorem freeze_version [F.IsComplete μ] (hi : Compensated N g I)
    (h0 : ∀ z, z.2.1 = 0 → g z = 0)
    (hr : IsStoppingTime F (fun ω => (r ω : WithTop ℝ≥0)))
    (hf : MemLp (stopped (fun ω => (r ω : WithTop ℝ≥0)) g) 2 (μ.prod (intensity α)))
    (t : ℝ≥0) :
    (fun ω => I (min (r ω) t) ω) =ᵐ[μ] N.process (hi.predictable.stopped hr) hf t := by
  have ht : IsStoppingTime F (fun _ => (⊤ : WithTop ℝ≥0)) := by intro u; simp
  let K : Localization α μ F (stopped (fun ω => (r ω : WithTop ℝ≥0)) g) :=
    ⟨fun _ _ => ⊤,fun _ => ht,fun _ => stopped_memLp ht hf,
      fun _ => ae_of_all _ fun _ => ⟨0,le_top⟩⟩
  exact ((freeze_integral hi.isIntegral h0 r).localized_eq (hi.predictable.stopped hr) K t).trans
    (N.localized_of_square _ K hf t)

theorem freeze_again [F.IsComplete μ] (hi : Compensated N g I)
    (h0 : ∀ z, z.2.1 = 0 → g z = 0)
    (hr : IsStoppingTime F (fun ω => (r ω : WithTop ℝ≥0)))
    (hf : MemLp (stopped (fun ω => (r ω : WithTop ℝ≥0)) g) 2 (μ.prod (intensity α)))
    (t u : ℝ≥0) :
    (fun ω => I (min (r ω) (min u t)) ω) =ᵐ[μ]
      N.process ((hi.predictable.stopped hr).stopped (isStoppingTime_const F t))
        (stopped_memLp (isStoppingTime_const F t) hf) u := by
  have hs : IsStoppingTime F (fun ω => (min (r ω) t : WithTop ℝ≥0)) := hr.min_const t
  have he : stopped (fun ω => (min (r ω) t : WithTop ℝ≥0)) g =
      stopped (fun _ => (t : WithTop ℝ≥0)) (stopped (fun ω => (r ω : WithTop ℝ≥0)) g) := by
    funext z
    simp only [stopped,indicator,untilSet,mem_ofPred_eq,le_min_iff]
    split_ifs <;> grind
  have hm : MemLp (stopped (fun ω => ((min (r ω) t : ℝ≥0) : WithTop ℝ≥0)) g)
      2 (μ.prod (intensity α)) := by
    simp only [WithTop.coe_min,he]
    exact stopped_memLp (isStoppingTime_const F t) hf
  have hh : IsStoppingTime F (fun ω => ((min (r ω) t : ℝ≥0) : WithTop ℝ≥0)) := by
    simpa only [WithTop.coe_min] using hs
  apply EventuallyEq.trans _ (show N.process (hi.predictable.stopped hh) hm u =ᵐ[μ] _ from ?_)
  · simpa only [min_assoc,min_comm t u] using freeze_version hi h0 hh hm u
  · unfold MarkedPRM.process
    rw [N.integral_congr (hi.predictable.stopped hh) hm
      ((hi.predictable.stopped hr).stopped (isStoppingTime_const F t))
      (stopped_memLp (isStoppingTime_const F t) hf) (show stopped (fun ω => ((min (r ω) t : ℝ≥0) : WithTop ℝ≥0)) g
      =ᵐ[μ.prod (intensity α)] _ from EventuallyEq.of_eq (by simpa only [WithTop.coe_min] using he))]

end Unified.Theory11
