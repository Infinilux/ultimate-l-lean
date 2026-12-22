import UltimateL_SectionStart
import UltimateL_CountableLabels
import UltimateL_CaptureFinal

/-!
# Start with any finite list of names below λ

The parameters are not required to be definable from the representing
function. Both the countable labels and the capture lift of
Lemma 2.8 are constructed here.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace

universe u
variable {D : Structure.{u}}
variable (C : D.Models ZFC) {a : Parameters D} {P R W : D.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))


theorem param_low (A : a.RankData I) {τ B : D.Domain} (vb : V_d I a.lam B)
    (tv : D.mem τ B) : D.mem τ a.low := by
  have lt := A.lamSuccSucc.1.1.transitive _ A.lamSuccSucc.2.1 _ A.lamSucc.2.1
  have μ := ZF.ordinalAddition_left_member_mem_value Z I A.lamSuccSucc.1.1
    (A.towerData.omega.isOrdinal (ZF.modelsKP Z)) lt A.lowSum
  exact v_transitive_l I A.lowRank _ (ZF.v_mem_l I Z vb A.lowRank μ) τ tv

theorem start_with_parameter (wf : WellFounded D.mem) (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (A : a.Data I)
    (sc : Intro.SupercompactAt I a.delta) (strongTheta : D.IsRegularCardinal I a.theta ∧ D.IsStrongLimitCardinal I a.theta)
    (upper : a.Upper I W P R)
    {n : Nat} (v : Fin n → D.Domain) (tv : ∀ i, D.mem (v i) a.low) :
    ∃ K, ∃ s : Start C a P R K, ∃ t : Fin n → (rt_model_l s.z.B s.z.nb).Domain,
      ∀ i, (s.z.j (t i)).val = v i := by
  have std := (std_omega_acc_iff_l (ZF.modelsKP Z) A.towerData.omega).mp (wf.apply _)
  have side := named_side C std upper
  have strong := (inaccessible C sc).2.1
  obtain ⟨X,hx,cap,tx⟩ := capture_with_parameter C A strong v (fun i => A.low_sub Z _ (tv i))
  have xp := (side.carrier X).mpr hx
  obtain ⟨K,gen,kx⟩ := internal_generic_l (side.cond_order C) enum onto xp
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ xp))
  obtain ⟨z⟩ := section_two C wf A strong strongTheta side gen
    (lemma_2_8_supercompact (C := C) std sc A) (MeasureStep.can_label C A sc wf)
  obtain ⟨b,hb,gb⟩ := z.initial X kx cap
  have pre := named_preimage C z.nb z.na A.toRankData side gen z.range
  obtain ⟨f,jf⟩ := pre a.f (by simp [Parameters.lowNames])
  obtain ⟨κ,jκ⟩ := pre a.kappa (by simp [Parameters.lowNames])
  obtain ⟨lam,jlam⟩ := pre a.lam (by simp [Parameters.lowNames])
  have tr := v_transitive_l I A.middleRank _ (ZF.v_mem_l I Z A.lowRank A.middleRank A.thetaAbove)
  have exists_t (i : Fin n) : ∃ t, (z.j t).val = v i := by
    obtain ⟨t,eq⟩ := (z.range ⟨v i,tr _ (tv i)⟩).mpr ⟨X,kx,tx i⟩
    exact ⟨t,congrArg Subtype.val eq⟩
  exact ⟨K,⟨z,side,gen,⟨X,kx,cap⟩,b,hb,gb,f,jf,κ,jκ,lam,jlam⟩,Classical.axiomOfChoice exists_t⟩

variable {k : Kind} {ω κ δ μ θ V p f B : D.Domain} {n : Nat}

/-- Use the precise supplied μ and θ, rather than replacing the
reflected cuts by arbitrary inaccessible cardinals. -/
theorem parameter_at_cuts (wf : WellFounded D.mem) (enum : Nat → D.Domain)
    (onto : Function.Surjective enum)
    (sc : Intro.SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (cond : D.mem p P) (dm : D.mem δ μ) (base : V_d I μ B) (ki : D.mem κ B)
    (fi : D.mem f B) (v : Fin n → D.Domain) (tv : ∀ i, D.mem (v i) B) (lt : D.mem μ θ) (reg : D.IsRegularCardinal I θ)
    (strong : D.IsStrongLimitCardinal I θ) :
    ∃ a, Parameters.ForInput a k ω κ δ μ θ V P R p f ∧
      D.IsStrongLimitCardinal I a.theta ∧
      ∃ L Q S T J O, a.Realized I L Q S T J O ∧
        ∃ K, ∃ s : Start C a J O K, ∃ t : Fin n → (rt_model_l s.z.B s.z.nb).Domain,
          ∀ i, (s.z.j (t i)).val = v i := by
  obtain ⟨a,spec,st,_,L,Q,S,T,J,O,real⟩ :=
    realize_at_inaccessible C sc tower cond dm base ki fi lt reg strong
  refine ⟨a,spec,st,L,Q,S,T,J,O,real,?_⟩
  have sc' : Intro.SupercompactAt I a.delta := spec.delta.symm ▸ sc
  exact start_with_parameter C wf enum onto real.toData sc' ⟨spec.theta.symm ▸ reg, st⟩ real.upper
    v (fun i => param_low C real.toRankData (spec.lam.symm ▸ base) (tv i))

theorem parameter_for_woodins (wf : WellFounded D.mem) (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (woods : D.SatisfiesSentence Axioms.woodin_proper)
    (sc : Intro.SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (cond : D.mem p P) (dm : D.mem δ μ) (base : V_d I μ B) (ki : D.mem κ B)
    (fi : D.mem f B) (v : Fin n → D.Domain) (tv : ∀ i, D.mem (v i) B) :
    ∃ θ a, Parameters.ForInput a k ω κ δ μ θ V P R p f ∧
      D.IsStrongLimitCardinal I a.theta ∧
      ∃ L Q S T J O, a.Realized I L Q S T J O ∧
        ∃ K, ∃ s : Start C a J O K, ∃ t : Fin n → (rt_model_l s.z.B s.z.nb).Domain,
          ∀ i, (s.z.j (t i)).val = v i := by
  obtain ⟨θ,lt,_,reg,strong⟩ := woodin_cut C woods tower.omega (v_ordinal_l I base)
  exact ⟨θ,parameter_at_cuts C wf enum onto sc tower cond dm base ki fi v tv lt reg strong⟩

end UltimateL.CoveringInternal
