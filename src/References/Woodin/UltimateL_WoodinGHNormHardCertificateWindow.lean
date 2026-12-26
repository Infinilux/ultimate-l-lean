import UltimateL_WoodinGHNormCertificateRead
import UltimateL_WoodinGHNormActualGeneratorSeed
import UltimateL_WoodinGHNormNamedReflection
import UltimateL_WoodinGHNormThetaZeroWitness

/-! Real-coded existence, at the unchanged hard minimum. Start with an
original generator B (not a minimizer and not a named extra parameter
of the read formula), then name the signed cone seed, Jensen recursion
certificate, and all read parameters in the same real structure. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Specialize the proven common stage interpreter to the fixed (z,r,b,D) read. -/
noncomputable def ghNormActualWindowRead : Rt_form_m 6 :=
  ghNormStageRead_t ghNormODRealRead_m gh_norm_od_real_read_closed 4 5 (fun i => i.castSucc.castSucc)

set_option maxHeartbeats 1800000 in
theorem gh_norm_hard_certificate_window {w R I x f g E A S U β ζ θ B Y : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I)
    (xr : M.mem x R) (th : Theta J R θ) (zero : GhNormThetaZero Z R θ)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (br : M.MemberSubset B R) (source : Seed (M:=M) B R Y) (gen : ∀ y, La_d Y y) :
    ∃ P S₀ T H G γ D W₀ F₀ A₀ b r nar nb nD,
      (∀ V, M.mem V P ↔ M.MemberSubset V R ∧ GhSignedReducible Z R I V B) ∧
      Seed (M:=M) P R S₀ ∧ (∀ y, La_d S₀ y) ∧
      M.TransitiveSet T ∧ GhNormCertificateDiagram Z w R f g T H G ∧
      M.IsOrdinal γ ∧ M.IsOrdinal b ∧ M.mem b D ∧
      Rc_cert_d ja_op_s (ja_env_l S₀) A₀ F₀ W₀ ∧ M.mem γ A₀ ∧ Rd_entry_d γ D F₀ ∧
      Ja_d S₀ γ D ∧ M.mem r R ∧ M.mem nar R ∧ GhCodePair w f g r f nar ∧ Rd_entry_d nar r G ∧
      M.mem nb R ∧ Rd_entry_d nb b G ∧ M.mem nD R ∧ Rd_entry_d nD D G ∧
      (∀ z a, M.mem z R → GhCodePair w f g z f a →
        (M.mem z E ↔ Rt_truth_d H R ghNormActualWindowRead (fun i => [a,nar,nb,nD,f,g].get i))) ∧
      GhFixedGoal (M:=M) x f g E R ∧
      (∀ V, M.MemberSubset V R → GhFixedGoal (M:=M) x f g V R → GhSignedReducible Z R I E V) := by
  obtain ⟨P,S₀,FS,cone,seed,all,rs,fn,onto⟩ := gh_norm_actual_generator_seed Z real words br source gen
  obtain ⟨r,t,rr,ort,pay⟩ := gh_norm_hard_fixed_od_real Z real idx xr th zero hard
  have pay' z (zr : M.mem z R) := (pay z zr).trans
    (Formula.closed_env_l (η:=⟨fun i => [z,r,t].get i,fun _ => S₀⟩)
      ghNormODRealRead_m gh_norm_od_real_read_closed rfl)
  obtain ⟨T,N,γ,D,F₀,W₀,A₀,b,tr,_,inc,fn',onto',_,dT,_,_,_,bT,bD,og,ob,cert,entry,rf,ja,reads⟩ :=
    gh_norm_real_named_reflection Z real idx all seed.transitive rs fn onto rr ort
      ghNormODRealRead_m gh_norm_od_real_read_closed pay'
  have rt : M.MemberSubset R T := fun z zr => inc z (seed.transitive R rs z zr)
  obtain ⟨H,G,chart⟩ := gh_norm_certificate_diagram Z real idx tr rt fn' onto'
  obtain ⟨nb,nbr,nbe⟩ := chart.surj b bT
  obtain ⟨nD,nDr,nDe⟩ := chart.surj D dT
  obtain ⟨nar,narp⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K ((real.2 r).mp rr)) idx.fst
  have nrr := (real.2 nar).mpr (fn0_function_l K narp.1)
  have nre := chart.anchors r nar rr narp
  refine ⟨P,S₀,T,H,G,γ,D,W₀,F₀,A₀,b,r,nar,nb,nD,cone,seed,all,tr,chart,
    og,ob,bD,cert,entry,rf,ja,rr,nrr,narp,nre,nbr,nbe,nDr,nDe,?_,hard.1.2.1,hard.1.2.2.1⟩
  intro z a zr za
  let v : Fin 6 → M.Domain := fun i => [a,nar,nb,nD,f,g].get i
  let η : Env M 4 := ⟨fun i => [z,r,b,D].get i,fun _ => D⟩
  have ar := (real.2 a).mpr (fn0_function_l K za.1)
  have realnames : ∀ i : Fin 4, M.mem (v i.castSucc.castSucc) R :=
    Fin.cases ar (Fin.cases nrr (Fin.cases nbr (Fin.cases nDr (fun j => j.elim0))))
  have names : ∀ i : Fin 4, Rd_entry_d (v i.castSucc.castSucc) (η.bound i) G :=
    Fin.cases (chart.anchors z a zr za) (Fin.cases nre (Fin.cases nbe (Fin.cases nDe (fun j => j.elim0))))
  exact (reads z zr).trans (gh_norm_diagram_chi_exact Z chart ghNormODRealRead_m
    gh_norm_od_real_read_closed 4 5 (fun i=>i.castSucc.castSucc) v rfl rfl realnames names).symm

#print axioms gh_norm_hard_certificate_window
end UltimateL.Intro.RankMarker