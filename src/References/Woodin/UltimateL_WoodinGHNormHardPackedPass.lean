import UltimateL_WoodinGHNormHardCertificateWindow
import UltimateL_WoodinGHNormExternalEval
import UltimateL_WoodinGHNormCanonicalFamily

/-! Actual realization of the passing-row half of the certificate problem,
including the genuine ambient minimum of the unchanged original test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead

private theorem certValue_iff (R x f g H c : M.Domain) (q : Rt_form_m 4) :
    GhNormCertValue R x f g q H c ↔ Rt_truth_d H R q (fun i => [c,x,f,g].get i) := by
  have eq : (Fin.cases c (fun i => [x,f,g].get i) : Fin 4 → M.Domain) =
      fun i => [c,x,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
  exact Iff.of_eq (congrArg (Rt_truth_d H R q) eq)

set_option maxHeartbeats 350000 in
/-- On the actual θ₀=Θ hard branch, no valid-certificate oracle or
successful row is assumed. A single four-slot template and a constructed
real oracle realize the original E as a genuinely globally minimal passing
row. Admissibility/minimal *certificate selection* is separate. -/
theorem gh_norm_hard_packed_passing {w R I x f g E A S U β ζ θ B Y : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I)
    (xr : M.mem x R) (th : Theta J R θ) (zero : GhNormThetaZero Z R θ)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (br : M.MemberSubset B R) (source : Seed (M:=M) B R Y) (gen : ∀ y, La_d Y y) :
    ∃ H, M.MemberSubset H R ∧
      GhNormCertPassingRow Z w R I x f g (ghNormExternalEval ghNormActualWindowRead) H := by
  obtain ⟨_,_,_,D,G,_,_,_,_,_,t,r,nar,nb,nD,_,_,_,_,chart,_,_,_,_,_,_,_,rr,_,ap,_,nbr,_,nDr,_,
    answers,pass,least⟩ := gh_norm_hard_certificate_window Z real idx words xr th zero hard br source gen
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  obtain ⟨m,mp⟩ := gh_codePair_exists Z real.1 idx (rf nb nbr) (rf nD nDr)
  have mr := (real.2 m).mpr (fn0_function_l K mp.1)
  obtain ⟨H,hs,data,md⟩ := gh_norm_pack_oracle_lanes Z real idx chart.sub mr
  refine ⟨H,hs,r,E,rr,hard.1.1,?_,pass,least⟩
  intro z zr
  obtain ⟨az,azp⟩ := gh_codePair_exists Z real.1 idx (rf z zr) idx.fst
  have agree := answers z az zr azp
  have same {c} (cc : GhCodePair w f g r z c) :
      GhNormCertValue R x f g (ghNormExternalEval ghNormActualWindowRead) H c ↔ M.mem z E := by
    have rd := gh_norm_external_eval_on_pair Z (w:=w) (R:=R) (f:=f) (g:=g) (H:=H) (K₀:=D)
      (label:=m) (x:=x) (r:=r) (z:=z) (c:=c) (az:=az) (ar:=nar) (b:=nb) (d:=nD)
      real idx ghNormActualWindowRead data md
      xr rr zr nbr nDr cc azp ap mp
    exact (certValue_iff R x f g H c (ghNormExternalEval ghNormActualWindowRead)).trans
      (rd.trans agree.symm)
  constructor
  · intro yes
    obtain ⟨c,pc⟩ := gh_codePair_exists Z real.1 idx (rf r rr) (rf z zr)
    exact ⟨c,(real.2 c).mpr (fn0_function_l K pc.1),pc,(same pc).mpr yes⟩
  · rintro ⟨c,_,pc,yes⟩
    exact (same pc).mp yes

#print axioms gh_norm_hard_packed_passing
end UltimateL.Intro.RankMarker
