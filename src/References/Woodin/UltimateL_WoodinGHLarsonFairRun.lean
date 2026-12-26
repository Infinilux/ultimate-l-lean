import UltimateL_WoodinGHLarsonConcreteCheck
import UltimateL_WoodinGHLarsonFairSchedule
import YesMetaZFC.SetTheory.Ord.Recursion

/-! Deterministically replay the fixed I strategy against a fair
player-II response to a fixed global generic. The model really has a
single finite-history move graph and a single entire play. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Jobs: tag o names a digit, tag e hits a dense row indexed by a
previous move, tag t supplies a common lower bound for two previous
moves which are in G. A job with a future argument is not yet active. -/
set_predicate GhLarsonJobWitness / ghLarsonJobWitness_m (N o e t G L B τ x h c p) in M using J :=
  ⟪p ∈ G ∧
    ((∃ i a, Np_d(N,o,i,c) ∧ rd_entry0_sat_l(i,a,x) ∧ GhLarsonNamePair(τ,p,i,a)) ∨
     (∃ i j D, Np_d(N,e,i,c) ∧ rd_entry0_sat_l(i,j,h) ∧ rd_entry0_sat_l(j,D,B) ∧ p ∈ D) ∨
     (∃ k i j a b, Np_d(N,t,k,c) ∧ Np_d(N,i,j,k) ∧
       rd_entry0_sat_l(i,a,h) ∧ rd_entry0_sat_l(j,b,h) ∧ a ∈ G ∧ b ∈ G ∧
       rd_entry0_sat_l(p,a,L) ∧ rd_entry0_sat_l(p,b,L)))⟫

/-- Take the least actual candidate, with a fixed global-generic
condition as fallback only when the current job is inactive. -/
set_predicate GhLarsonJobResponse / ghLarsonJobResponse_m (N o e t G L B τ x h c p p₀) in M using Z, J :=
  ⟪(GhLarsonJobWitness(N,o,e,t,G,L,B,τ,x,h,c,p) ∧
    ∀ q ∈ p, ¬ GhLarsonJobWitness(N,o,e,t,G,L,B,τ,x,h,c,q)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(p,p₀) ∧
     ∀ q ∈ G, ¬ GhLarsonJobWitness(N,o,e,t,G,L,B,τ,x,h,c,q))⟫

set_predicate GhLarsonMove / ghLarsonMove_m (w D O sigma S N o e t G L B τ x h p p₀) in M using Z, J :=
  ⟪∃ n ∈ w, Fn0_d(n,D,h) ∧
    ((n ∈ O ∧ rd_entry0_sat_l(h,p,sigma)) ∨
     (n ∉ O ∧ ∃ c ∈ w, rd_entry0_sat_l(n,c,S) ∧ GhLarsonJobResponse(N,o,e,t,G,L,B,τ,x,h,c,p,p₀)))⟫

include Z in
private theorem larson_job_response_value {κ N o e t G L B τ x h c p₀ : M.Domain}
    (ok : M.IsOrdinal κ) (sub : M.MemberSubset G κ) (pG : M.mem p₀ G) :
    ∃ p, M.mem p G ∧ GhLarsonJobResponse Z N o e t G L B τ x h c p p₀ ∧
      ∀ q, GhLarsonJobResponse Z N o e t G L B τ x h c q p₀ → p=q := by
  classical
  by_cases ex : ∃ q, GhLarsonJobWitness Z N o e t G L B τ x h c q
  · obtainₛ V,cut := ⟪q ∈ G | GhLarsonJobWitness(N,o,e,t,G,L,B,τ,x,h,c,q)⟫ using J
    obtain ⟨q,jq⟩ := ex
    obtain ⟨p,pV,min⟩ := KP.mem_minimal_exists_d K ⟨q,(cut q).mpr ⟨jq.1,jq⟩⟩
    obtain ⟨pG',jp⟩ := (cut p).mp pV
    have least r (rp : M.mem r p) (jr : GhLarsonJobWitness Z N o e t G L B τ x h c r) : False :=
      min r ((cut r).mpr ⟨jr.1,jr⟩) rp
    refine ⟨p,pG',.inl ⟨jp,least⟩,?_⟩
    rintro r (⟨jr,rmin⟩|⟨_,no⟩)
    · rcases ok.compare_eq_l Z.1 (sub p pG') (sub r jr.1) with eq|lt|gt
      · exact eq
      · exact (rmin p lt jp).elim
      · exact (least r gt jr).elim
    · exact (no p pG' jp).elim
  · have none : ∀ q, M.mem q G → ¬ GhLarsonJobWitness Z N o e t G L B τ x h c q :=
      fun q _ jq => ex ⟨q,jq⟩
    refine ⟨p₀,pG,.inr ⟨rfl,none⟩,?_⟩
    rintro q (⟨jq,_⟩|⟨e,_⟩)
    · exact (ex ⟨q,jq⟩).elim
    · exact e.symm

include Z in
/-- The composite strategy is a genuine total graph on the finite
history set H, and reads the original sigma on I turns. -/
theorem gh_larson_fair_move_table {w κ D H O sigma S N o e t G L B τ x p₀ : M.Domain}
    (ord : M.IsOrdinal κ) (words : Fseq_space_d J w D H)
    (dκ : M.MemberSubset D κ) (sub : M.MemberSubset G D) (pG : M.mem p₀ G)
    (sig : M.IsSetFunctionFromTo J sigma H D) (sched : M.IsSetFunctionFromTo J S w w) :
    ∃ U, M.IsSetFunctionFromTo J U H D ∧
      ∀ h p, Rd_entry_d h p U ↔ M.mem h H ∧ GhLarsonMove Z w D O sigma S N o e t G L B τ x h p p₀ := by
  classical
  have single h {n p q : M.Domain} (hf : Fn0_d n D h)
      (hp : (M.mem n O ∧ Rd_entry_d h p sigma) ∨
        (¬ M.mem n O ∧ ∃ c, M.mem c w ∧ Rd_entry_d n c S ∧
          GhLarsonJobResponse Z N o e t G L B τ x h c p p₀))
      (hq : GhLarsonMove Z w D O sigma S N o e t G L B τ x h q p₀) : p=q := by
    obtain ⟨m,_,hf',hnext⟩ := hq
    have eq := hf.domain_eq_l Z.1 hf'
    have hnext' : (M.mem n O ∧ Rd_entry_d h q sigma) ∨
        (¬ M.mem n O ∧ ∃ c, M.mem c w ∧ Rd_entry_d n c S ∧
          GhLarsonJobResponse Z N o e t G L B τ x h c q p₀) := eq.symm ▸ hnext
    rcases hp with ⟨own,hp⟩|⟨off,c,_,nc,cp⟩
    · rcases hnext' with ⟨_,hq⟩|⟨off,_⟩
      · exact sig.1.2 h p q hp hq
      · exact (off own).elim
    · rcases hnext' with ⟨own,_⟩|⟨_,b,_,nb,bq⟩
      · exact (off own).elim
      · have cc := sched.1.2 n c b nc nb
        obtain ⟨r,_,_,uniq⟩ := larson_job_response_value Z (h:=h) (c:=c) (N:=N) (o:=o)
          (e:=e) (t:=t) (L:=L) (B:=B) (τ:=τ) (x:=x) ord
          (fun a ag => dκ a (sub a ag)) pG
        exact (uniq p cp).symm.trans (uniq q (cc.symm ▸ bq))
  obtainₛ (point) U,uf,read := ⟪h ∈ H ↦ p ∈ D | GhLarsonMove(w,D,O,sigma,S,N,o,e,t,G,L,B,τ,x,h,p,p₀)⟫ using J
  case value =>
    intro h hh
    obtain ⟨n,nw,fh⟩ := (words h).mp hh
    have hf := fn0_of_function_l K fh
    by_cases own : M.mem n O
    · obtain ⟨p,pD,hp⟩ := sig.2.2 h hh
      refine ⟨p,pD,⟨n,nw,hf,.inl ⟨own,hp⟩⟩,?_⟩
      exact fun q hq => single h hf (.inl ⟨own,hp⟩) hq
    · obtain ⟨c,cw,nc⟩ := sched.2.2 n nw
      obtain ⟨p,pG',resp,_⟩ := larson_job_response_value Z (h:=h) (c:=c) (N:=N) (o:=o)
        (e:=e) (t:=t) (L:=L) (B:=B) (τ:=τ) (x:=x) ord
        (fun a ag => dκ a (sub a ag)) pG
      refine ⟨p,sub p pG',⟨n,nw,hf,.inr ⟨own,c,cw,nc,resp⟩⟩,?_⟩
      exact fun q hq => single h hf (.inr ⟨own,c,cw,nc,resp⟩) hq
  exact ⟨U,uf,read⟩

include Z in
/-- Bounded transfinite recursion on the actual ω applies the set
map U to a genuine prefix, not to a metatheoretic list of moves. -/
theorem gh_larson_run_of_move_table {w D H U : M.Domain}
    (hw : M.IsOmega w) (words : Fseq_space_d J w D H) (uf : M.IsSetFunctionFromTo J U H D) :
    ∃ y, M.IsSetFunctionFromTo J y w D ∧
      ∀ i, M.mem i w → ∀ h, M.IsRestrictionOf J h y i → ∀ p,
        Rd_entry_d i p y → Rd_entry_d h p U := by
  let ρ : Env M 1 := ⟨fun _ => U,fun _ => U⟩
  let step : BinarySchema 1 := ⟨closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)⟩
  have read h p : step.denote ρ h p ↔ Rd_entry_d h p U := by
    simp only [step,schema_eval,rd_entry0_sat_l Z.1]
    rfl
  have inHist h (hs : M.IsSequenceInBelow J h w D) : M.mem h H := by
    obtain ⟨_,n,nw,_,hf⟩ := hs
    exact (words h).mpr ⟨n,nw,hf⟩
  have total : M.IsClassFunctionOnSequencesInBelow J (step.denote ρ) w D := by
    intro h hh
    obtain ⟨p,_,hp⟩ := uf.2.2 h (inHist h hh)
    exact ⟨p,(read h p).mpr hp,fun q hq => uf.1.2 h q p ((read h q).mp hq) hp⟩
  have maps : M.MapsSequencesInBelowInto J (step.denote ρ) w D :=
    fun h p _ hp => uf.output_mem_of_pairMember ((read h p).mp hp)
  obtain ⟨y,yr,_⟩ := ZF.recursiveSequenceIn_existsUnique Z J ρ step (hw.isOrdinal K) total maps
  refine ⟨y,yr.1.2,fun i iw h hh p ip => ?_⟩
  obtain ⟨h',hh',step'⟩ := yr.2 i iw p ip
  exact hh'.eq Z.1 hh ▸ (read h' p).mp step'

#print axioms gh_larson_fair_move_table
#print axioms gh_larson_run_of_move_table
end UltimateL.Intro.RankMarker
